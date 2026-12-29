"""Archive generation for tagged sums, generic vectors and recursive lists."""

import zlib


def enumeration(rec, widths):
    name, wire = rec.name, "Archived" + rec.name
    tag = name + "Tag"
    fields = [("tag", tag, 1, "")]
    for i, variant in enumerate(rec.fields):
        ty = variant.element
        if ty:
            fields.append((f"data{i}", ty, widths[ty], "false" if ty == "bool" else "0"))
    fields.sort(key=lambda f: -f[2])
    pad = -sum(f[2] for f in fields) % fields[0][2]
    if pad:
        fields.append(("_pad", f"[u8;{pad}]", pad, f"[0u8;{pad}]"))
    tags = " ".join(v.name + "," for v in rec.fields)
    members = " ".join(f"{f}: {ty}," for f, ty, _, _ in fields)
    save, read, meaning = [], [], []
    for i, variant in enumerate(rec.fields):
        case = name + "::" + variant.name
        label = tag + "::" + variant.name
        pattern = case + ("(x)" if variant.element else "")
        value = case + (f"(wire.data{i})" if variant.element else "")
        contents = " ".join(
            f"{f}: {label if f == 'tag' else 'x' if f == f'data{i}' else default},"
            for f, _, _, default in fields)
        meaning.append(f"{label}=>{value},")
        save.append(f"""
            {pattern}=>{{
                let wire={wire}{{{contents}}};
                let exact:@(Self::restore(snap!(wire))===snap!(self))=
                    prove!(_) by |g:Goal| g.open(names!(Self::restore)).check();
                wire # (exact)
            }},
        """)
        read.append(f"""
            {label}=>{{
                let out={value};
                let exact:@(snap!(out)===Self::restore(snap!(wire)))=
                    prove!(_) by |g:Goal| g.open(names!(Self::restore)).substitute().check();
                out # (exact)
            }},
        """)
    return f"""
    #[repr(u8)]
    #[derive(Copy,IntoBytes,TryFromBytes)]
    enum {tag} {{ {tags} }}
    #[repr(C)]
    #[derive(Copy,IntoBytes,TryFromBytes)]
    pub struct {wire} {{ {members} }}
    impl Archive<{wire}> for {name} {{
        logic fn restore(wire:Snap<{wire}>)->Snap<Self> {{
            match wire.tag {{ {' '.join(meaning)} }}
        }}
    }}
    impl Serialize<{wire}> for {name} {{
        fn archive(self)->(wire:{wire}) gives(@(Self::restore(snap!(wire))===snap!(self))) {{
            match self {{ {' '.join(save)} }}
        }}
    }}
    impl Deserialize<{wire}> for {name} {{
        fn deserialize(wire:{wire})->(out:Self) gives(@(snap!(out)===Self::restore(snap!(wire)))) {{
            match wire.tag {{ {' '.join(read)} }}
        }}
    }}
    """


def schema(rec):
    key = f"RV2:{rec.shape}:{rec.name}:" + ":".join(
        f"{f.name}:{f.element}" for f in rec.fields)
    return zlib.crc32(key.encode())


def collection(rec):
    name = rec.name
    field, t = rec.fields[0].name, rec.param
    bounds = f"{t}:Copy+IntoBytes+TryFromBytes"
    return f"""
    impl<{bounds}> {name}<{t}> {{
        pub fn save(&self,out:&mut [u8])->(n:Option<usize>)
            gives(@(match n {{None=>snap!(final!(out))===snap!(out),Some(s)=>s<=final!(out).len()}}))
        {{
            rkyv::sequence::save<{t}>({schema(rec)},&self.{field}.as_slice(),&mut out)
        }}
        pub fn checked_round_trip(&self,out:&mut [u8])->(result:Option<Self>)
            needs(&Heap,&Abort,@(0<foundation::mem::layout_size<{t}>()),@(foundation::mem::layout_fits<[{t}]>()))
            gives(@(match snap!(result) {{
                Some(v)=> rkyv::records::elements<{t}>(v.{field})===rkyv::records::elements<{t}>(snap!(self).{field}),
                None=>0===0,
            }}))
        {{
            let xs=&rkyv::records::values(&self.{field});
            let raw=&xs.view<[u8]>();
            let Some(size)=rkyv::sequence::preflight<{t}>(&raw,out.len()) else {{return None;}};
            let head=rkyv::sequence::Sequence{{schema:{schema(rec)},size:size as u32}};
            let Some(decoded)=rkyv::transfer::put_and_read(&mut out[..8],head) else {{return None;}};
            if decoded.size as usize != size || decoded.schema != {schema(rec)} {{return None;}}
            let Some(data)=rkyv::transfer::round_trip_vec<{t}>(&xs,&mut out[8..size]) else {{return None;}};
            let column={name}{{{field}:data}};
            let _kept:@(rkyv::records::elements<{t}>(snap!(column).{field})===rkyv::records::elements<{t}>(snap!(self).{field}))=_;
            Some(column)
        }}
        pub fn release(self) {{
            let {name}{{{field}}}=self;
            let mut xs={field};
            xs.clear();
            xs.deinit();
        }}
        pub fn load<k:Lifetime>(bytes:Ref<k,[u8]>)->Option<Ref<k,[{t}]>> needs(&Alive<k>) {{
            rkyv::sequence::load<{t},k>({schema(rec)},bytes)
        }}
        pub fn deserialize<k:Lifetime>(view:Ref<k,[{t}]>)->(out:{name}<{t}>) needs(&Alive<k>,&Heap,&Abort)
            gives(@(rkyv::records::elements<{t}>(snap!(out).{field})===view))
        {{
            let items=&view.deref();
            let data=rkyv::records::copy_vec(&items);
            let _copy:@(rkyv::records::elements<{t}>(snap!(data))===view)=_;
            {name}{{{field}:data}}
        }}
    }}
    """


def chain(rec, widths):
    """Flatten optional boxed successors in traversal order, with a depth limit."""
    name = rec.name
    data = next(f for f in rec.fields if f.kind == "value")
    link = next(f.name for f in rec.fields if f.kind == "next")
    t, value = data.element, data.name
    width = widths[t]
    return f"""
    impl {name}{{
        // Reach the end before writing on the way back. Every failure
        // happens before the first write, including depth exhaustion.
        fn emit(&self,out:&mut [u8],offset:usize)->(r:Option<usize>)
            gives(@(final!(out).len()===out.len()),
                  @(match r {{None=>snap!(final!(out))===snap!(out),
                              Some(n)=>n<=out.len() && offset<n && n<={8+128*width}}}))
        {{
            if offset>{8+127*width} {{return None;}}
            let end=offset+{width};
            if end>out.len() {{return None;}}
            match &self.{link} {{
                None=>{{
                    out[offset..end].copy_from_slice(&self.{value}.view<[u8]>());
                    Some(end)
                }},
                Some(b)=>{{
                    let child=&b.get();
                    let Some(last)=child.emit(&mut out,end) else {{return None;}};
                    out[offset..end].copy_from_slice(&self.{value}.view<[u8]>());
                    Some(last)
                }},
            }}
        }}
        pub fn save(&self,out:&mut [u8])->(r:Option<usize>)
            gives(@(match r {{None=>snap!(final!(out))===snap!(out),Some(n)=>n<=final!(out).len() && n>8}}))
        {{
            let Some(size)=self.emit(&mut out,8) else {{return None;}};
            let head=rkyv::sequence::Sequence{{schema:{schema(rec)},size:size as u32}};
            out[0..8].copy_from_slice(&head.view<[u8]>());
            Some(size)
        }}
        pub fn load<k:Lifetime>(bytes:Ref<k,[u8]>)->Option<Ref<k,[{t}]>> needs(&Alive<k>) {{
            let items=rkyv::sequence::load<{t},k>({schema(rec)},bytes)?;
            let count=rkyv::api::count(items);
            if count==0 || count>128 {{return None;}}
            Some(items)
        }}
        pub fn deserialize<k:Lifetime>(view:Ref<k,[{t}]>)->Option<Self> needs(&Alive<k>,&Heap,&Abort) {{
            let xs=&view.deref();
            let mut i=xs.len();
            if i==0 || i>128 {{return None;}}
            let mut tail:Option<Box<{name},Malloc>> = None;
            let mut bound:@(i<=xs.len())=_;
            while i>1 {{
                i-=1;
                let node={name}{{{value}:xs[i],{link}:tail}};
                let boxed:Result<Box<{name},Malloc>,{name}> = Box::new(node);
                tail=Some(boxed.or_abort());
                bound=_;
            }}
            Some({name}{{{value}:xs[0],{link}:tail}})
        }}
        pub fn release(self){{
            let {name}{{{value}:_head,{link}:rest}}=self;
            let mut cursor=rest;
            loop {{
                match cursor {{
                    None=>return,
                    Some(b)=>{{
                        let {name}{{{value}:_x,{link}:next}}=b.into_inner();
                        cursor=next;
                    }},
                }}
            }}
        }}
    }}
    """
