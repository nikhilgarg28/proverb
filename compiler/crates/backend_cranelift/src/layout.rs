use proverb_codegen::Result;
use proverb_erase::{Program, Type, TypeId};

#[derive(Clone, Debug)]
pub(crate) struct Layout {
    pub size: u32,
    pub align: u32,
    pub fields: Vec<u32>,
    pub variants: Vec<Vec<u32>>,
}
pub(crate) fn align(size: u32, alignment: u32) -> Result<u32> {
    size.checked_add(alignment - 1)
        .map(|n| n & !(alignment - 1))
        .filter(|n| *n <= i32::MAX as u32)
        .ok_or_else(|| "native layout exceeds the supported object size".into())
}
impl Layout {
    fn scalar(size: u32) -> Self {
        Self {
            size,
            align: size,
            fields: vec![],
            variants: vec![],
        }
    }
}
/// Internal layout matches the current C representation for explicit runtime
/// bindings. Only qualified extern types make a public C-layout promise.
pub(crate) fn layouts(p: &Program) -> Result<Vec<Layout>> {
    fn tuple(
        ts: impl Iterator<Item = TypeId>,
        p: &Program,
        out: &mut [Option<Layout>],
    ) -> Result<Layout> {
        let mut l = Layout::scalar(1);
        l.size = 0;
        for t in ts {
            get(t, p, out)?;
            let f = out[t.0].as_ref().unwrap();
            l.size = align(l.size, f.align)?;
            l.fields.push(l.size);
            l.size = l.size.checked_add(f.size).ok_or("native layout overflow")?;
            l.align = l.align.max(f.align);
        }
        l.size = align(l.size.max(1), l.align)?;
        Ok(l)
    }
    fn get(t: TypeId, p: &Program, out: &mut [Option<Layout>]) -> Result<()> {
        if out[t.0].is_some() {
            return Ok(());
        }
        let l = match p.types[t.0] {
            Type::U32 => Layout::scalar(4),
            Type::Bool | Type::Unit => Layout::scalar(1),
            Type::Pointer(_) => Layout::scalar(8),
            Type::Struct(s) => tuple(p.structs[s].fields.iter().map(|f| f.ty), p, out)?,
            Type::Enum(e) => {
                let mut l = Layout::scalar(4);
                let mut union_size = 0;
                let mut union_align = 1;
                for v in &p.enums[e].variants {
                    let v = tuple(v.fields.iter().copied(), p, out)?;
                    union_align = union_align.max(v.align);
                    union_size = union_size.max(v.size);
                    l.variants.push(v.fields);
                }
                if p.enums[e].variants.iter().any(|v| !v.fields.is_empty()) {
                    let payload = align(4, union_align)?;
                    l.align = l.align.max(union_align);
                    l.size = align(
                        payload
                            .checked_add(union_size)
                            .ok_or("native layout overflow")?,
                        l.align,
                    )?;
                    for v in &mut l.variants {
                        for field in v {
                            *field += payload;
                        }
                    }
                }
                l
            }
        };
        out[t.0] = Some(l);
        Ok(())
    }
    let mut out = vec![None; p.types.len()];
    for i in 0..p.types.len() {
        get(TypeId(i), p, &mut out)?;
    }
    Ok(out.into_iter().map(Option::unwrap).collect())
}
