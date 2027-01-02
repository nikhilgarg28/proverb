S="(i64, i64, i64, i64) tail"
fs={}
names=["cut_done","cut_wait","c3b","c3","c2b","c2","c1b","c1","c0b","c0","go"]
I={n:i for i,n in enumerate(names)}
def fn(n,body,refs=()):
    pre="    sig0 = "+S+"\n"+"".join(f"    fn{i} = colocated u0:{I[r]} sig0\n" for i,r in enumerate(refs))
    print(f"function u0:{I[n]}{S} {{\n{pre}block0(v0: i64, v1: i64, v2: i64, v3: i64):\n{body}}}\n")
fn("cut_done","""  v4 = load.i64 v0+32
  v5 = iadd_imm v4, -1
  store v5, v0+32
  v6 = load.i64 v0+8
  brif v6, block1, block2
block2:
  return
block1:
  v7 = load.i64 v6+24
  store v7, v0+8
  store v6, v0
  v8 = load.i64 v6
  v9 = load.i64 v6+8
  v10 = load.i64 v6+16
  v11 = iconst.i64 1
  return_call_indirect sig0, v8(v0, v9, v10, v11)
""")
fn("cut_wait","""  v4 = load.i32 v0+40
  brif v4, block1, block2
block1:
  v5 = load.i64 v1
  return_call_indirect sig0, v5(v0, v1, v2, v3)
block2:
  v6 = load.i64 v0
  store v1, v6+8
  v7 = load.i64 v1
  store v7, v6
  store v2, v6+16
  v8 = load.i64 v6+40
  v9 = iadd v8, v3
  store v9, v6+40
  v10 = iconst.i64 0
  store v10, v6+24
  v11 = load.i64 v0+8
  brif v11, block3, block4
block3:
  v12 = load.i64 v0+16
  store v6, v12+24
  jump block5
block4:
  store v6, v0+8
  jump block5
block5:
  store v6, v0+16
  v13 = load.i64 v0+24
  v14 = iadd_imm v13, 1
  store v14, v0+24
  v15 = load.i64 v0+8
  v16 = load.i64 v15+24
  store v16, v0+8
  store v15, v0
  v17 = load.i64 v15
  v18 = load.i64 v15+8
  v19 = load.i64 v15+16
  v20 = iconst.i64 1
  return_call_indirect sig0, v17(v0, v18, v19, v20)
""")
def after(n,size,expr): fn(n,f"  v4 = iadd_imm v1, -{size}\n  v5 = load.i64 v4\n  v6 = load.i64 v4+8\n  v7 = load.i64 v4+16\n{expr}  return_call_indirect sig0, v5(v0, v4, v2, v20)\n")
after("c3b",32,"  v8 = load.i64 v4+24\n  v9 = iadd v6, v7\n  v20 = iadd v9, v8\n")
after("c2b",32,"  v8 = load.i64 v4+24\n  v9 = imul v7, v3\n  v10 = iadd v6, v9\n  v20 = iadd v10, v8\n")
after("c1b",88,"  v8 = band_imm v3, 63\n  v9 = iadd v4, v8\n  v10 = sload8.i64 v9+24\n  v11 = imul v7, v3\n  v12 = iadd v6, v11\n  v20 = iadd v12, v10\n")
def call(n,size,mid,arg,k,callee): fn(n,f"""  v4 = isub v2, v1
  v5 = icmp_imm ult v4, {size+8}
  trapnz v5, user1
{mid}  v30 = iadd_imm v1, {size}
  v31 = func_addr.i64 fn0
  store v31, v30
{arg}  return_call fn1(v0, v30, v2, v40)
""",(k,callee))
call("c3",32,"  store v3, v1+8\n  v6 = bxor_imm v3, 5\n  store v6, v1+16\n  v7 = iadd_imm v3, 7\n  store v7, v1+24\n","  v40 = iadd_imm v3, 0\n","c3b","cut_wait")
call("c2",32,"  store v3, v1+8\n  v6 = bxor_imm v3, 3\n  store v6, v1+16\n  v7 = iadd_imm v3, 1\n  store v7, v1+24\n","  v40 = imul_imm v3, 3\n","c2b","c3")
call("c1",88,"  store v3, v1+8\n  v6 = bxor_imm v3, 9\n  store v6, v1+16\n  v7 = band_imm v3, 255\n  v8 = imul_imm v7, 0x0101_0101_0101_0101\n"+"".join(f"  store v8, v1+{24+8*i}\n" for i in range(8)),"  v40 = iadd_imm v3, 2\n","c1b","c2")
fn("c0b","""  v4 = iadd_imm v1, -16
  v5 = load.i64 v4+8
  v6 = iadd_imm v5, -1
  store v6, v4+8
  brif v6, block1, block2
block2:
  v7 = load.i64 v0
  v8 = load.i64 v7+40
  v9 = iadd v8, v3
  store v9, v7+40
  v10 = load.i64 v4
  return_call_indirect sig0, v10(v0, v4, v2, v3)
block1:
  v11 = func_addr.i64 fn0
  store v11, v1
  return_call fn1(v0, v1, v2, v3)
""",("c0b","c1"))
fn("c0","""  v4 = load.i64 v0
  v5 = load.i64 v4+32
  store v5, v1+8
  v6 = iadd_imm v1, 16
  v7 = func_addr.i64 fn0
  store v7, v6
  return_call fn1(v0, v6, v2, v3)
""",("c0b","c1"))
print(f"""function u0:{I['go']}(i64, i64, i64, i64, i64) system_v {{
    sig0 = {S}
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64):
  call_indirect sig0, v4(v0, v1, v2, v3)
  return
}}""")
