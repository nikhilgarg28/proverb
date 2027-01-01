use proverb_codegen::c_call::{self, Convention, Passing};
use proverb_codegen::native_layout::{self, Layout, WordKind, words};
use proverb_erase::*;

pub(crate) fn scalar(p: &Program, t: TypeId) -> Option<String> {
    match p.types[t.0] {
        Type::U32 | Type::Char => Some("i32".into()),
        Type::Integer { bits, .. } => Some(format!("i{bits}")),
        Type::Float(32) => Some("i32".into()),
        Type::Float(64) => Some("i64".into()),
        Type::Bool => Some("i8".into()),
        Type::Pointer(_) | Type::FnPtr(..) | Type::ForeignFn => Some("ptr".into()),
        _ => None,
    }
}
/// How Proverb functions call each other. `extern` ones use C's convention.
pub(crate) const CONVENTION: &str = "swiftcc ";
/// A register's worth of a value: where it is, and LLVM's type of it.
#[derive(Clone)]
pub(crate) struct Word {
    pub at: u32,
    pub ty: String,
    /// The pieces to access it in, as their places in the word and their sizes
    /// in bytes, or none for all at once.
    pub pieces: Vec<(u32, u32)>,
}
#[derive(Clone)]
pub(crate) enum Pass {
    Void,
    Scalar(String),
    Pointer,
    /// A borrowed slice: the address of its elements, then its length and
    /// what [`length_end`] says of it.
    Slice(Option<i64>),
    /// A borrowed slice in C: the address of its elements, then its length as
    /// a `size_t`. Two arguments (`foreign.borrow`), or a struct as the result
    /// (`foreign.borrow.result`).
    ForeignSlice,
    /// A small value between Proverb functions.
    Words(Vec<Word>),
    /// A small struct in C, as words of 8 bytes behind registers that stay
    /// unused (`c_call::Pass::Words`).
    Chunks {
        count: usize,
        skipped: usize,
    },
    /// In C, the address of a copy that the callee may write to.
    Copy,
    /// In C, a copy on the stack.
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
/// The words of a value that travels between Proverb functions, if it is small.
pub(crate) fn small(p: &Program, layouts: &[Layout], t: TypeId) -> Pass {
    words(p, layouts, t).map_or(Pass::Pointer, |words| {
        let ty = |kind| match kind {
            WordKind::Address => "ptr".into(),
            WordKind::Bytes(n) => format!("i{}", n * 8),
            WordKind::Vector { lanes, bytes } => format!("<{lanes} x i{}>", bytes * 8),
        };
        let word = |w: native_layout::Word| Word {
            at: w.at,
            ty: ty(w.kind),
            pieces: match w.kind {
                WordKind::Bytes(n) if !w.cuts.is_empty() => {
                    let starts = std::iter::once(0).chain(w.cuts.iter().copied());
                    let ends = w.cuts.iter().copied().chain([n]);
                    starts
                        .zip(ends)
                        .map(|(from, to)| (from, to - from))
                        .collect()
                }
                _ => vec![],
            },
        };
        Pass::Words(words.into_iter().map(word).collect())
    })
}
/// LLVM's type of a result of these words.
pub(crate) fn together(words: &[Word]) -> String {
    match words {
        [word] => word.ty.clone(),
        _ => {
            let types: Vec<_> = words.iter().map(|w| w.ty.as_str()).collect();
            format!("{{ {} }}", types.join(", "))
        }
    }
}
impl Abi {
    /// How functions of the program call each other.
    pub fn new(p: &Program, layouts: &[Layout], params: &[(Mode, TypeId)], result: TypeId) -> Self {
        let size = layouts[result.0].size;
        let alignment = layouts[result.0].align;
        let result = if size == 0 {
            Pass::Void
        } else if let Some(s) = scalar(p, result) {
            Pass::Scalar(s)
        } else {
            small(p, layouts, result)
        };
        let borrowed_slice =
            |mode, t: TypeId| mode != Mode::Value && matches!(p.types[t.0], Type::Slice(_));
        let args: Vec<Pass> = params
            .iter()
            .map(|&(mode, t)| {
                if p.zero_sized(t) {
                    Pass::Void
                } else if borrowed_slice(mode, t) {
                    Pass::Slice(length_end(p, layouts, t))
                } else if mode != Mode::Value {
                    Pass::Scalar("ptr".into())
                } else {
                    scalar(p, t).map_or_else(|| small(p, layouts, t), Pass::Scalar)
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
                Mode::Value => String::new(),
                _ if p.is_foreign_object(t) => String::new(),
                // What lies in a cell is written behind the `&`, and the last
                // right to it may let another thread free the place before
                // the call ends (`cell.holds`). The place of a `static mut`
                // is written too, and anyone can name it
                // (`static.mut.handle`).
                Mode::Shared if p.shared_writes(t) => String::new(),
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
            foreign: false,
            size,
            align: alignment,
            arg_ext,
            ret_ext: "",
        }
    }
    /// How C calls the function, or the function calls C, on this machine
    /// ([`Passing`]). A parameter or result is passed as the value C sees for
    /// it (`Program::c_value`).
    fn c(p: &Program, layouts: &[Layout], f: &Function) -> Self {
        let convention = Convention::host().expect("a platform that this backend knows");
        let passing = Passing::new(convention, p, layouts, f);
        let pass = |pass, mode, t| match pass {
            c_call::Pass::Void => Pass::Void,
            c_call::Pass::Scalar if mode == Mode::Value => {
                Pass::Scalar(scalar(p, t).expect("a scalar"))
            }
            c_call::Pass::Scalar => Pass::Scalar("ptr".into()),
            c_call::Pass::Slice => Pass::ForeignSlice,
            c_call::Pass::Words { count, skipped } => Pass::Chunks { count, skipped },
            c_call::Pass::Stack(size) => Pass::Stack(size),
            c_call::Pass::Address => Pass::Copy,
        };
        // What the giver of a small number fills the rest of its register with.
        let extension = |t: TypeId| match p.types[t.0] {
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
        };
        let (args, arg_ext) = (f.c_params().iter().zip(passing.args))
            .map(|(a, how)| {
                let t = c_call::seen(p, a.mode, f.locals[a.local.0].ty);
                let ext = match a.mode {
                    Mode::Value if convention.extends_arguments() => extension(t),
                    _ => "",
                };
                (pass(how, a.mode, t), ext.to_string())
            })
            .unzip();
        let result = p.c_value(f.result).1;
        Self {
            args,
            result: match pass(passing.result, Mode::Value, result) {
                Pass::Copy => Pass::Pointer,
                other => other,
            },
            foreign: true,
            size: layouts[result.0].size,
            align: layouts[result.0].align,
            arg_ext,
            ret_ext: match convention.extends_results() {
                true => extension(result),
                false => "",
            },
        }
    }
    /// The ABI of a call through a pointer of the type `fn(params) -> result`,
    /// which doesn't say whether two of the places may be one
    /// (`Param::apart`).
    pub fn pointer(
        p: &Program,
        layouts: &[Layout],
        params: &[(Mode, TypeId)],
        result: TypeId,
    ) -> Self {
        let mut abi = Self::new(p, layouts, params, result);
        abi.arg_ext.iter_mut().for_each(overlapping);
        abi
    }
    pub fn function(p: &Program, layouts: &[Layout], id: usize, foreign: bool) -> Self {
        let f = &p.functions[id];
        if foreign {
            return Self::c(p, layouts, f);
        }
        let params = (f.params.iter())
            .map(|a| (a.mode, f.locals[a.local.0].ty))
            .collect::<Vec<_>>();
        let mut abi = Self::new(p, layouts, &params, f.result);
        for (a, ext) in f.params.iter().zip(&mut abi.arg_ext) {
            if !a.apart {
                overlapping(ext);
            }
            if let Some(limits) = a.limits
                && let Some(bits) = p.types[f.locals[a.local.0].ty.0].unsigned_bits()
            {
                *ext = range(bits, limits);
            }
        }
        abi
    }
    /// The convention of the function, with a space after it. On x86-64
    /// `swiftcc` returns four words in registers, and the C convention three.
    pub fn convention(&self) -> &'static str {
        if self.foreign { "" } else { CONVENTION }
    }
    pub fn ret(&self) -> String {
        match &self.result {
            Pass::Scalar(s) => format!("{}{s}", self.ret_ext),
            Pass::Chunks { count: 1, .. } => "i64".into(),
            Pass::Chunks { count: 2, .. } => "{ i64, i64 }".into(),
            Pass::ForeignSlice => "{ ptr, i64 }".into(),
            Pass::Words(words) => together(words),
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
                Pass::Pointer | Pass::Copy => ps.push("ptr".into()),
                Pass::Slice(end) => {
                    ps.push(format!("ptr {ext}"));
                    ps.push(match end {
                        Some(end) => format!("i64 range(i64 0, {end})"),
                        None => "i64".into(),
                    });
                }
                Pass::ForeignSlice => ps.extend(["ptr".into(), "i64".into()]),
                Pass::Words(words) => ps.extend(words.iter().map(|w| w.ty.clone())),
                Pass::Chunks { count, skipped } => {
                    ps.extend((0..skipped + count).map(|_| "i64".into()))
                }
                Pass::Stack(n) => ps.push(format!("ptr byval([{n} x i8]) align 8")),
            }
        }
        ps
    }
}
/// Takes back the promise that no other argument overlaps the place.
fn overlapping(ext: &mut String) {
    if let Some(rest) = ext.strip_prefix("noalias") {
        *ext = rest.trim_start().into();
    }
}
/// One more than the most elements a slice can have, as LLVM's ranges end. No
/// object has more than `isize::MAX` bytes, so neither do a slice's elements.
/// Only `usize` limits the number of elements that have no bytes.
pub fn length_end(p: &Program, layouts: &[Layout], slice: TypeId) -> Option<i64> {
    let most = native_layout::most_elements(p, layouts, slice)?;
    // After `i64::MAX` comes the same bits as 2^63, which LLVM takes unsigned.
    Some(most.wrapping_add(1))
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
