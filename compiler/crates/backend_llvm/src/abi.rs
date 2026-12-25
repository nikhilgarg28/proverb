use proverb_codegen::native_layout::Layout;
use proverb_erase::*;

pub(crate) fn scalar(p: &Program, t: TypeId) -> Option<String> {
    match p.types[t.0] {
        Type::U32 | Type::Char => Some("i32".into()),
        Type::Integer { bits, .. } => Some(format!("i{bits}")),
        Type::Float(32) => Some("i32".into()),
        Type::Float(64) => Some("i64".into()),
        Type::Bool => Some("i8".into()),
        Type::Pointer(_) | Type::FnPtr(..) => Some("ptr".into()),
        _ => None,
    }
}
#[derive(Clone)]
pub(crate) enum Pass {
    Void,
    Scalar(String),
    Pointer,
    /// A borrowed slice: the address of its elements, then its length.
    Slice,
    /// A borrowed slice in C: the address of its elements, then its length as
    /// a `size_t`. Two arguments (`foreign.borrow`), or a struct as the result
    /// (`foreign.borrow.result`).
    ForeignSlice,
    Chunks(usize),
    Stack(u32),
}
#[derive(Clone)]
pub(crate) struct Abi {
    pub args: Vec<Pass>,
    pub result: Pass,
    pub foreign: bool,
    pub size: u32,
    pub align: u32,
    arg_ext: Vec<String>,
    ret_ext: &'static str,
}
impl Abi {
    /// `exported`: C calls it, so a borrow is an address even where the type
    /// has no bytes (`foreign.borrow`).
    pub fn new(
        p: &Program,
        layouts: &[Layout],
        params: &[(Mode, TypeId)],
        result: TypeId,
        foreign: bool,
        exported: bool,
    ) -> Self {
        let extension = |t: TypeId| {
            if foreign {
                match p.types[t.0] {
                    Type::Bool
                    | Type::Integer {
                        bits: 8 | 16,
                        signed: false,
                    } => "zeroext ",
                    Type::Integer {
                        bits: 8 | 16,
                        signed: true,
                    } => "signext ",
                    _ => "",
                }
            } else {
                ""
            }
        };
        let ret_ext = extension(result);
        let size = layouts[result.0].size;
        let alignment = layouts[result.0].align;
        let result = if size == 0 {
            Pass::Void
        } else if let Some(s) = scalar(p, result) {
            Pass::Scalar(s)
        } else if foreign && matches!(p.types[result.0], Type::Slice(_)) {
            Pass::ForeignSlice
        } else if foreign && size <= 16 {
            Pass::Chunks(size.div_ceil(8) as usize)
        } else {
            Pass::Pointer
        };
        let borrowed_slice =
            |mode, t: TypeId| mode != Mode::Value && matches!(p.types[t.0], Type::Slice(_));
        let mut gprs = usize::from(matches!(result, Pass::Pointer));
        let args: Vec<Pass> = params
            .iter()
            .map(|&(mode, t)| {
                if p.zero_sized(t) && !(exported && mode != Mode::Value) {
                    return Pass::Void;
                }
                if borrowed_slice(mode, t) {
                    if !foreign {
                        return Pass::Slice;
                    }
                    gprs = (gprs + 2).min(6);
                    return Pass::ForeignSlice;
                }
                if mode != Mode::Value || scalar(p, t).is_some() {
                    gprs = (gprs + 1).min(6);
                    return Pass::Scalar(if mode != Mode::Value {
                        "ptr".into()
                    } else {
                        scalar(p, t).unwrap()
                    });
                }
                if !foreign {
                    return Pass::Pointer;
                }
                let size = layouts[t.0].size;
                let n = size.div_ceil(8) as usize;
                if size <= 16 && gprs + n <= 6 {
                    gprs += n;
                    Pass::Chunks(n)
                } else {
                    Pass::Stack(size)
                }
            })
            .collect();
        // Core keeps a borrowed place exclusive for the whole call: nothing
        // else reaches it while `&mut` holds it, and nothing writes to it
        // while `&` does (`values.exclusive`, `core.check.call`). A slice's
        // place is its elements: LLVM learns that they do not overlap those of
        // another argument only from a parameter that is their address. A value
        // comes back to a `&mut` place whether or not the body writes one
        // (`values.modes.meaning`), so LLVM may write there where the body
        // doesn't. A slice's size isn't known here.
        let arg_ext = params
            .iter()
            .map(|&(mode, t)| match mode {
                Mode::Value => extension(t).to_string(),
                _ if foreign || p.is_foreign_object(t) => String::new(),
                Mode::Shared if borrowed_slice(mode, t) => "noalias readonly".into(),
                Mode::Mutable if borrowed_slice(mode, t) => "noalias".into(),
                Mode::Shared => {
                    let size = layouts[t.0].size;
                    format!("noalias readonly dereferenceable({size})")
                }
                Mode::Mutable => {
                    format!("noalias writable dereferenceable({})", layouts[t.0].size)
                }
            })
            .collect();
        Self {
            args,
            result,
            foreign,
            size,
            align: alignment,
            arg_ext,
            ret_ext,
        }
    }
    /// A function of the C ABI passes a parameter or result as the value C
    /// sees for it (`Program::c_value`).
    pub fn function(p: &Program, layouts: &[Layout], id: usize, foreign: bool) -> Self {
        let f = &p.functions[id];
        let passed = |mode: Mode, t: TypeId| match mode {
            Mode::Value if foreign => p.c_value(t).1,
            _ => t,
        };
        let mut abi = Self::new(
            p,
            layouts,
            &f.params
                .iter()
                .map(|a| (a.mode, passed(a.mode, f.locals[a.local.0].ty)))
                .collect::<Vec<_>>(),
            passed(Mode::Value, f.result),
            foreign,
            foreign && f.body.is_some(),
        );
        if !foreign {
            for (a, ext) in f.params.iter().zip(&mut abi.arg_ext) {
                if let Some(limits) = a.limits
                    && let Some(bits) = p.types[f.locals[a.local.0].ty.0].unsigned_bits()
                {
                    *ext = range(bits, limits);
                }
            }
        }
        abi
    }
    pub fn ret(&self) -> String {
        match &self.result {
            Pass::Scalar(s) => format!("{}{s}", self.ret_ext),
            Pass::Chunks(1) => "i64".into(),
            Pass::Chunks(2) => "{ i64, i64 }".into(),
            Pass::ForeignSlice => "{ ptr, i64 }".into(),
            Pass::Void | Pass::Pointer => "void".into(),
            _ => unreachable!(),
        }
    }
    pub fn params(&self) -> Vec<String> {
        let mut ps = Vec::new();
        if matches!(self.result, Pass::Pointer) {
            ps.push(if self.foreign {
                format!("ptr sret([{} x i8]) align {}", self.size, self.align)
            } else {
                "ptr".into()
            });
        }
        for (a, ext) in self.args.iter().zip(&self.arg_ext) {
            match a {
                Pass::Void => (),
                Pass::Scalar(s) => ps.push(format!("{s} {ext}").trim().into()),
                Pass::Pointer => ps.push("ptr".into()),
                Pass::Slice => ps.extend([format!("ptr {ext}"), "i32".into()]),
                Pass::ForeignSlice => ps.extend(["ptr".into(), "i64".into()]),
                Pass::Chunks(n) => ps.extend((0..*n).map(|_| "i64".into())),
                Pass::Stack(n) => ps.push(format!("ptr byval([{n} x i8]) align 8")),
            }
        }
        ps
    }
}
/// LLVM's `range` ends just after `most`, and after the largest value at 0.
fn range(bits: u32, Limits { least, most }: Limits) -> String {
    let end = if most == IntegerValue::unsigned_max(bits) {
        0
    } else {
        most + 1
    };
    format!("range(i{bits} {least}, {end})")
}
