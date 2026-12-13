//! Read-only PIR1 scalar subset. Bounds and encoding checks here are
//! separate from the compiler's semantic IR verification.
use proverb_erase::{Op, Overflow, Type};

pub const OPS: [Op; 16] = {
    use Op::*;
    [
        Add, Sub, Mul, Div, Mod, Shl, Shr, BitAnd, BitOr, BitXor, Eq, Lt, Ne, Le, Gt, Ge,
    ]
};
pub const MODES: [Overflow; 3] = [Overflow::Checked, Overflow::Proved, Overflow::Wrapping];
pub const TYPES: [Type; 10] = {
    use Type::*;
    [
        U32,
        Bool,
        Unit,
        Integer {
            bits: 8,
            signed: false,
        },
        Integer {
            bits: 8,
            signed: true,
        },
        Integer {
            bits: 16,
            signed: false,
        },
        Integer {
            bits: 16,
            signed: true,
        },
        Integer {
            bits: 32,
            signed: true,
        },
        Integer {
            bits: 64,
            signed: false,
        },
        Integer {
            bits: 64,
            signed: true,
        },
    ]
};

pub fn take<'a>(s: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (x, rest) = s.split_at_checked(n)?;
    *s = rest;
    Some(x)
}

fn byte(s: &mut &[u8]) -> Option<u8> {
    Some(take(s, 1)?[0])
}

pub fn word(s: &mut &[u8]) -> Option<usize> {
    Some(u32::from_le_bytes(take(s, 4)?.try_into().ok()?) as usize)
}

pub fn var(s: &mut &[u8]) -> Option<u32> {
    let mut x = 0;
    for shift in (0..=28).step_by(7) {
        let b = byte(s)?;
        if shift == 28 && b > 15 {
            return None;
        }
        x |= u32::from(b & 127) << shift;
        if b < 128 {
            return (shift == 0 || b != 0).then_some(x);
        }
    }
    None
}

#[derive(Clone, Copy)]
pub struct Table<'a> {
    offsets: &'a [u8],
    data: &'a [u8],
    width: usize,
}
impl<'a> Table<'a> {
    pub fn read(mut s: &'a [u8], n: usize, width: usize) -> Option<Self> {
        if !matches!(width, 1 | 2 | 4) {
            return None;
        }
        let offsets = take(&mut s, n.checked_add(1)?.checked_mul(width)?)?;
        let t = Self {
            offsets,
            data: s,
            width,
        };
        (t.offset(0)? == 0 && t.offset(n)? == s.len()).then_some(t)
    }
    fn offset(&self, i: usize) -> Option<usize> {
        let mut b = self.offsets.get(i.checked_mul(self.width)?..)?;
        match self.width {
            1 => Some(byte(&mut b)? as usize),
            2 => Some(u16::from_le_bytes(take(&mut b, 2)?.try_into().ok()?) as usize),
            _ => word(&mut b),
        }
    }
    pub fn get(&self, i: usize) -> Option<&'a [u8]> {
        self.data
            .get(self.offset(i)?..self.offset(i.checked_add(1)?)?)
    }
}

#[derive(Clone, Copy)]
pub struct Image<'a> {
    pub n: usize,
    pub types: &'a [u8],
    functions: Table<'a>,
}
impl<'a> Image<'a> {
    // Header only. No scan over unrelated functions.
    pub fn open(mut s: &'a [u8]) -> Option<Self> {
        if take(&mut s, 4)? != b"PIR1" {
            return None;
        }
        let n = word(&mut s)?;
        let nt = word(&mut s)?;
        let nb = word(&mut s)?;
        let offsets = take(&mut s, n.checked_add(1)?.checked_mul(4)?)?;
        let types = take(&mut s, nt)?;
        let functions = Table {
            offsets,
            data: s,
            width: 4,
        };
        (nb == s.len() && functions.offset(0)? == 0 && functions.offset(n)? == nb).then_some(Self {
            n,
            types,
            functions,
        })
    }
    pub fn function(&self, i: usize) -> Option<Body<'a>> {
        Body::read(self.functions.get(i)?, self.types.len(), self.n)
    }
    pub fn valid(&self) -> Option<()> {
        for &t in self.types {
            TYPES.get(t as usize)?;
        }
        for i in 0..self.n {
            self.function(i)?.visit(|_| {})?;
        }
        Some(())
    }
}

#[derive(Clone, Copy)]
pub struct Body<'a> {
    pub params: u8,
    pub result: u8,
    pub entry: u8,
    pub count: u8,
    pub locals: &'a [u8],
    code: Table<'a>,
    functions: usize,
}

#[derive(Debug, Clone, Copy)]
pub enum Arg {
    Local(u8),
    Bool(bool),
    Num(u32),
}

#[derive(Debug, Clone, Copy)]
pub enum Inst<'a> {
    Block(&'a [u8]),
    If(Arg, u8, u8),
    Loop(u8, u8),
    Break(u8),
    Continue(u8),
    End(u8),
    Return(Arg),
    Assert(Arg),
    Use(u8, Arg),
    Call(u8, u32, Args<'a>),
    Prim(u8, Op, Overflow, Arg, Arg),
}

#[derive(Debug, Clone, Copy)]
pub struct Args<'a> {
    n: u8,
    bytes: &'a [u8],
    limit: usize,
}

impl Args<'_> {
    pub fn each(self, mut f: impl FnMut(Arg)) -> Option<()> {
        let mut s = self.bytes;
        for _ in 0..self.n {
            f(arg(&mut s, self.limit)?);
        }
        s.is_empty().then_some(())
    }
}

fn arg(s: &mut &[u8], limit: usize) -> Option<Arg> {
    let b = byte(s)?;
    Some(match b {
        0..128 if (b as usize) < limit => Arg::Local(b),
        128..252 => Arg::Num(u32::from(b - 128)),
        252 | 253 => Arg::Bool(b == 253),
        254 => Arg::Num(var(s).filter(|&n| n >= 124)?),
        _ => return None,
    })
}
impl<'a> Body<'a> {
    fn read(mut s: &'a [u8], types: usize, functions: usize) -> Option<Self> {
        let &[params, n, result, entry, count, width] = take(&mut s, 6)? else {
            return None;
        };
        let locals = take(&mut s, n as usize)?;
        if params > n
            || result as usize >= types
            || entry >= count
            || locals.iter().any(|&t| t as usize >= types)
        {
            return None;
        }
        let code = Table::read(s, count as usize, width as usize)?;
        Some(Self {
            params,
            result,
            entry,
            count,
            locals,
            code,
            functions,
        })
    }
    pub fn instruction(&self, i: u8) -> Option<Inst<'a>> {
        let mut s = self.code.get(i as usize)?;
        let n = self.locals.len();
        let local = |s: &mut &[u8]| byte(s).filter(|&b| (b as usize) < n);
        // Lowering emits children before their parent on these fixtures.
        let child = |s: &mut &[u8]| byte(s).filter(|&b| b < i);
        let tag = byte(&mut s)?;
        let inst = match tag {
            0..32 => {
                let children = take(&mut s, tag as usize)?;
                if children.iter().any(|&j| j >= i) {
                    return None;
                }
                Inst::Block(children)
            }
            32 => Inst::If(arg(&mut s, n)?, child(&mut s)?, child(&mut s)?),
            33 => Inst::Loop(byte(&mut s)?, child(&mut s)?),
            34 => Inst::Break(byte(&mut s)?),
            35 => Inst::Continue(byte(&mut s)?),
            36 => Inst::End(local(&mut s)?),
            37 => Inst::Return(arg(&mut s, n)?),
            38 => Inst::Assert(arg(&mut s, n)?),
            39 => Inst::Use(local(&mut s)?, arg(&mut s, n)?),
            40 => {
                let dst = local(&mut s)?;
                let id = var(&mut s)?;
                if id as usize >= self.functions {
                    return None;
                }
                return Some(Inst::Call(
                    dst,
                    id,
                    Args {
                        n: byte(&mut s)?,
                        bytes: s,
                        limit: n,
                    },
                ));
            }
            64..112 => Inst::Prim(
                local(&mut s)?,
                OPS[(tag % 16) as usize],
                MODES[((tag - 64) / 16) as usize],
                arg(&mut s, n)?,
                arg(&mut s, n)?,
            ),
            _ => return None,
        };
        s.is_empty().then_some(inst)
    }
    pub fn visit(&self, mut f: impl FnMut(Inst<'a>)) -> Option<()> {
        for i in 0..self.count {
            let inst = self.instruction(i)?;
            if let Inst::Call(_, _, args) = inst {
                args.each(|_| {})?;
            }
            f(inst);
        }
        Some(())
    }
}
