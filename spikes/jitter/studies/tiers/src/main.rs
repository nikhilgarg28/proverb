// Single-threaded Linux x86-64 demo. The tiny bytecode has wrapping u32
// arithmetic. It is illustrative and does not implement Proverb semantics.
use cranelift_codegen::ir::{AbiParam, InstBuilder, MemFlagsData, UserFuncName, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Module, default_libcall_names};
use std::time::Instant;

type Entry = unsafe extern "C" fn(*const Version, u32) -> u32;
#[repr(C)]
struct Version {
    bar: Entry, // first field, offset zero
    body: &'static [Op],
}
#[derive(Clone, Copy)]
enum Op {
    Add(u32),
    Mul(u32),
}
unsafe extern "C" fn interpret(v: *const Version, mut x: u32) -> u32 {
    for &i in unsafe { (*v).body } {
        x = match i {
            Op::Add(k) => x.wrapping_add(k),
            Op::Mul(k) => x.wrapping_mul(k),
        };
    }
    x
}

enum Body<'a> {
    Caller,
    Bytecode(&'a [Op]),
}
fn compile(m: &mut JITModule, body: Body<'_>) -> Entry {
    let ptr = m.target_config().pointer_type();
    let mut sig = m.make_signature();
    sig.params.push(AbiParam::new(ptr));
    sig.params.push(AbiParam::new(types::I32));
    sig.returns.push(AbiParam::new(types::I32));
    let id = m.declare_anonymous_function(&sig).unwrap();
    let mut ctx = m.make_context();
    ctx.func.signature = sig.clone();
    ctx.func.name = UserFuncName::user(0, id.as_u32());
    let mut tmp = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut tmp);
    let block = b.create_block();
    b.append_block_params_for_function_params(block);
    b.switch_to_block(block);
    let v = b.block_params(block)[0];
    let mut x = b.block_params(block)[1];
    match body {
        Body::Caller => {
            let p = b.ins().load(ptr, MemFlagsData::new(), v, 0);
            let s = b.import_signature(sig);
            let call = b.ins().call_indirect(s, p, &[v, x]);
            let y = b.inst_results(call)[0];
            x = b.ins().iadd_imm_s(y, 1);
        }
        Body::Bytecode(ops) => {
            for &op in ops {
                x = match op {
                    Op::Add(k) => b.ins().iadd_imm_s(x, k as i64),
                    Op::Mul(k) => b.ins().imul_imm_s(x, k as i64),
                };
            }
        }
    }
    b.ins().return_(&[x]);
    b.seal_all_blocks();
    b.finalize(m.target_config());
    m.define_function(id, &mut ctx).unwrap();
    m.finalize_definitions().unwrap();
    // All emitted bodies have exactly the Entry ABI and the module stays alive.
    unsafe { std::mem::transmute::<*const u8, Entry>(m.get_finalized_function(id)) }
}
fn main() {
    let mut module = JITModule::new(JITBuilder::new(default_libcall_names()).unwrap());
    let foo = compile(&mut module, Body::Caller);
    let mut v1 = Version {
        bar: interpret,
        body: &[Op::Mul(2)],
    };
    let mut v2 = Version {
        bar: interpret,
        body: &[Op::Mul(3), Op::Add(4)],
    };
    let check = |v: &Version, expected: u32, label: &str| {
        let r = unsafe { foo(v, 20) };
        println!("same native foo(20), {label} -> {r}");
        assert_eq!(r, expected);
    };
    check(&v1, 41, "interpreted bar v1");
    v1.bar = compile(&mut module, Body::Bytecode(v1.body));
    check(&v1, 41, "native bar v1");
    check(&v2, 65, "interpreted bar v2");
    v2.bar = compile(&mut module, Body::Bytecode(v2.body));
    check(&v2, 65, "native bar v2");
    check(&v1, 41, "old snapshot after promoting v2");
    for v in [&v1, &v2] {
        for x in [0, 1, 42, u32::MAX, 1 << 31] {
            unsafe {
                assert_eq!(foo(v, x), interpret(v, x).wrapping_add(1));
            }
        }
    }
    let mut times = vec![];
    for k in 1..=1050u32 {
        let code = [Op::Mul(k), Op::Add(4)];
        let now = Instant::now();
        let entry = compile(&mut module, Body::Bytecode(&code));
        let elapsed = now.elapsed();
        let active = Version {
            bar: entry,
            body: &[],
        };
        assert_eq!(unsafe { foo(&active, 20) }, 20 * k + 5);
        if k > 50 {
            times.push(elapsed);
        }
    }
    times.sort_unstable();
    println!(
        "Warm 2-op callee through finalize, 1000 samples: median {:?}, p95 {:?}",
        times[499], times[949]
    );
    unsafe {
        module.free_memory();
    }
}
