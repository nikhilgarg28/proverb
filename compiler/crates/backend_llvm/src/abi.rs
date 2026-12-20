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
    arg_ext: Vec<&'static str>,
    ret_ext: &'static str,
}
impl Abi {
    pub fn new(
        p: &Program,
        layouts: &[Layout],
        params: &[(Mode, TypeId)],
        result: TypeId,
        foreign: bool,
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
        let arg_ext = params
            .iter()
            .map(|&(mode, t)| {
                if mode == Mode::Value {
                    extension(t)
                } else {
                    ""
                }
            })
            .collect();
        let size = layouts[result.0].size;
        let alignment = layouts[result.0].align;
        let result = if size == 0 {
            Pass::Void
        } else if let Some(s) = scalar(p, result) {
            Pass::Scalar(s)
        } else if foreign && size <= 16 {
            Pass::Chunks(size.div_ceil(8) as usize)
        } else {
            Pass::Pointer
        };
        let mut gprs = usize::from(matches!(result, Pass::Pointer));
        let args = params
            .iter()
            .map(|&(mode, t)| {
                if p.zero_sized(t) {
                    return Pass::Void;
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
    pub fn function(p: &Program, layouts: &[Layout], id: usize, foreign: bool) -> Self {
        let f = &p.functions[id];
        Self::new(
            p,
            layouts,
            &f.params
                .iter()
                .map(|a| (a.mode, f.locals[a.local.0].ty))
                .collect::<Vec<_>>(),
            f.result,
            foreign,
        )
    }
    /// Definition attributes only. The caller requires the sealed Core
    /// executable for this exact program. Arbitrary runtime IR can pass
    /// overlapping buffers, even with the same erased parameter modes.
    pub(super) fn checked_borrows(&mut self, p: &Program, f: &Function) {
        if self.foreign || f.body.is_none() || !f.linkage.is_internal() {
            return;
        }
        let plain = |t: TypeId| {
            matches!(
                p.types[t.0],
                Type::Integer { .. } | Type::U32 | Type::Bool | Type::Char | Type::Float(_)
            )
        };
        // No raw pointers, slice descriptors, indirect aggregate copies,
        // hidden result storage or user-defined interior representation.
        if !(plain(f.result) || p.types[f.result.0] == Type::Unit)
            || !f.params.iter().all(|a| {
                let t = f.locals[a.local.0].ty;
                plain(t)
                    || (a.mode != Mode::Value
                        && matches!(p.types[t.0], Type::Array(elem, _) if plain(elem)))
            })
        {
            return;
        }
        for (a, ext) in f.params.iter().zip(&mut self.arg_ext) {
            // values.exclusive and values.exclusive.extent cover the call.
            // Two shared borrows may coincide. LLVM noalias constrains
            // locations modified during the call, so this remains legal.
            *ext = match a.mode {
                Mode::Value => "",
                Mode::Shared => "noalias readonly",
                Mode::Mutable => "noalias",
            };
        }
    }
    pub fn ret(&self) -> String {
        match &self.result {
            Pass::Scalar(s) => format!("{}{s}", self.ret_ext),
            Pass::Chunks(1) => "i64".into(),
            Pass::Chunks(2) => "{ i64, i64 }".into(),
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
                Pass::Chunks(n) => ps.extend((0..*n).map(|_| "i64".into())),
                Pass::Stack(n) => ps.push(format!("ptr byval([{n} x i8]) align 8")),
            }
        }
        ps
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn checked_borrows_only_decorate_plain_private_signatures() {
        let p = Program {
            types: vec![
                Type::U32,
                Type::Array(TypeId(0), 256),
                Type::Pointer(TypeId(0)),
            ],
            ..Default::default()
        };
        let layouts = proverb_codegen::native_layout::layouts(&p).unwrap();
        let mut f = Function {
            name: "kernel".into(),
            linkage: Linkage::Internal,
            locals: vec![
                Local {
                    name: "x".into(),
                    ty: TypeId(1),
                },
                Local {
                    name: "y".into(),
                    ty: TypeId(1),
                },
            ],
            params: vec![
                Param {
                    local: LocalId(0),
                    mode: Mode::Shared,
                },
                Param {
                    local: LocalId(1),
                    mode: Mode::Mutable,
                },
            ],
            result: TypeId(0),
            body: Some(StmtId(0)),
            statements: vec![Stmt::Return(Operand::U32(0))],
        };
        let attrs = |f: &Function, checked: bool| {
            let params = f
                .params
                .iter()
                .map(|a| (a.mode, f.locals[a.local.0].ty))
                .collect::<Vec<_>>();
            let mut abi = Abi::new(&p, &layouts, &params, f.result, false);
            if checked {
                abi.checked_borrows(&p, f);
            }
            abi.params()
        };
        assert_eq!(attrs(&f, false), ["ptr", "ptr"]);
        assert_eq!(attrs(&f, true), ["ptr noalias readonly", "ptr noalias"]);
        f.linkage = Linkage::C;
        assert_eq!(attrs(&f, true), ["ptr", "ptr"]);
        f.linkage = Linkage::Internal;
        f.locals[0].ty = TypeId(2);
        assert_eq!(attrs(&f, true), ["ptr", "ptr"]);
    }
}
