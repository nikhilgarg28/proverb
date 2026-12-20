//! Stream one block at a time. Output lane j describes the window ending
//! at sample j, including windows that cross a block boundary.
use super::{Lower, WIDTH, vector};
use crate::tuning::WindowSource;
use proverb_codegen::optimize::{Input, Projection, Step, WindowOp};

enum Advance {
    Affine(Step),
    Ramp(String),
}

fn splat(bits: usize, k: u32) -> String {
    format!("<{}>", vec![format!("i{bits} {k}"); WIDTH].join(", "))
}

impl Lower<'_> {
    pub(super) fn window(
        &mut self,
        source: WindowSource<'_>,
        op: &WindowOp,
        count: u64,
        narrow: bool,
    ) {
        let pre = self.id();
        let body = self.id();
        let done = self.id();
        self.jump(&pre);
        self.label(&pre);
        let bits = if narrow { 16 } else { 32 };
        let ty = format!("<{WIDTH} x i{bits}>");
        let words = format!("<{WIDTH} x i32>");
        let initial = match source {
            WindowSource::Affine(fill, seed, _) => {
                let (start, jump) = self.affine_start(fill, seed);
                Some((start[0].clone(), Advance::Affine(jump)))
            }
            WindowSource::Samples(s) => {
                if let Input::Ramp(a) = s.input {
                    let (start, delta) = self.ramp_start(a, WIDTH);
                    Some((start, Advance::Ramp(delta)))
                } else {
                    None
                }
            }
        };
        self.jump(&body);
        self.label(&body);
        let next = self.id();
        let last = self.id();
        let total = self.id();
        let i = self.expr(format!("phi i64 [0, %{pre}], [%{next}, %{body}]"));
        let stream = initial.map(|(start, advance)| {
            let new = self.id();
            let state = self.expr(format!("phi {words} [{start}, %{pre}], [%{new}, %{body}]"));
            (state, new, advance)
        });
        let prior = if matches!(op, WindowOp::Peaks) {
            splat(bits, u32::MAX)
        } else {
            "zeroinitializer".to_owned()
        };
        let prev = self.expr(format!("phi {ty} [{prior}, %{pre}], [%{last}, %{body}]"));
        let load = |l: &mut Self| {
            let state = stream.as_ref().map(|s| s.0.clone());
            let (raw, projection) = match source {
                WindowSource::Affine(_, _, shift) => {
                    (state.unwrap(), Some(Projection::ShiftRight(shift)))
                }
                WindowSource::Samples(s) => {
                    (l.sample_input(s.input, &i, WIDTH, state), s.projection)
                }
            };
            let op = match projection {
                // Little-endian x86 puts the high half at index 2*j+1.
                // Gather before shifting to let LLVM select VPERMT2W.
                Some(Projection::ShiftRight(k)) if narrow && (24..32).contains(&k) => {
                    let halves = format!("<{} x i16>", 2 * WIDTH);
                    let x = l.expr(format!("bitcast {words} {raw} to {halves}"));
                    let indices =
                        vector(&std::array::from_fn::<_, WIDTH, _>(|j| (2 * j + 1) as u32));
                    let high = l.expr(format!(
                        "shufflevector {halves} {x}, {halves} poison, {words} {indices}"
                    ));
                    format!("lshr {ty} {high}, {}", splat(bits, k - 16))
                }
                Some(p) => {
                    let (op, k) = match p {
                        Projection::ShiftRight(k) => ("lshr", k),
                        Projection::Mask(k) => ("and", k),
                    };
                    let v = format!("{op} {words} {raw}, {}", splat(32, k));
                    if narrow {
                        format!("trunc {words} {} to {ty}", l.expr(v))
                    } else {
                        v
                    }
                }
                None => format!("zext <{WIDTH} x i8> {raw} to {ty}"),
            };
            l.ins(format!("%{last} = {op}"));
        };
        let lag = |l: &mut Self, k: usize| {
            if k == 0 {
                return format!("%{last}");
            }
            let indices = vector(&std::array::from_fn::<_, WIDTH, _>(|j| {
                (WIDTH + j - k) as u32
            }));
            l.expr(format!(
                "shufflevector {ty} {prev}, {ty} %{last}, {words} {indices}"
            ))
        };
        match op {
            WindowOp::Peaks => {
                // A peak is a strict rise followed by a non-rise. An initial
                // maximum suppresses the first rise. Never append a final fall.
                let mask = self.id();
                let carry = self.expr(format!("phi i64 [0, %{pre}], [%{mask}, %{body}]"));
                let acc = self.expr(format!("phi i32 [0, %{pre}], [%{total}, %{body}]"));
                load(self);
                let left = lag(self, 1);
                let rise = self.expr(format!("icmp ugt {ty} %{last}, {left}"));
                self.ins(format!("%{mask} = bitcast <{WIDTH} x i1> {rise} to i64"));
                let before = self.expr(format!(
                    "call i64 @llvm.fshl.i64(i64 %{mask}, i64 {carry}, i64 1)"
                ));
                let not = self.expr(format!("xor i64 %{mask}, -1"));
                let ends = self.expr(format!("and i64 {not}, {before}"));
                let pop = self.expr(format!("call i64 @llvm.ctpop.i64(i64 {ends})"));
                let add = self.expr(format!("trunc i64 {pop} to i32"));
                self.ins(format!("%{total} = add i32 {acc}, {add}"));
            }
            WindowOp::Filter { weights, shift } => {
                let acc = self.expr(format!(
                    "phi {ty} [zeroinitializer, %{pre}], [%{total}, %{body}]"
                ));
                let valid = u64::MAX << (weights.len() - 1);
                let enabled = self.expr(format!("phi i64 [{valid}, %{pre}], [-1, %{body}]"));
                load(self);
                let mut grouped = std::collections::BTreeMap::new();
                // Combine equal coefficients before multiplication. These
                // operations are in Z/(2^32) or bounded by the lane check.
                for (k, &w) in weights.iter().rev().enumerate() {
                    if w == 0 {
                        continue;
                    }
                    let v = lag(self, k);
                    let part = if let Some(old) = grouped.remove(&w) {
                        self.expr(format!("add {ty} {old}, {v}"))
                    } else {
                        v
                    };
                    grouped.insert(w, part);
                }
                let mut sum = None;
                for (k, v) in grouped {
                    let term = if k == 1 {
                        v
                    } else {
                        self.expr(format!("mul {ty} {v}, {}", splat(bits, k)))
                    };
                    sum = Some(if let Some(old) = sum {
                        self.expr(format!("add {ty} {old}, {term}"))
                    } else {
                        term
                    });
                }
                let scaled = self.expr(format!(
                    "lshr {ty} {}, {}",
                    sum.unwrap(),
                    splat(bits, *shift)
                ));
                let flags = self.expr(format!("bitcast i64 {enabled} to <{WIDTH} x i1>"));
                let add = self.expr(format!(
                    "select <{WIDTH} x i1> {flags}, {ty} {scaled}, {ty} zeroinitializer"
                ));
                self.ins(format!("%{total} = add {ty} {acc}, {add}"));
            }
        }
        if let Some((state, new, advance)) = stream {
            match advance {
                Advance::Affine(step) => self.advance(&state, &new, step),
                Advance::Ramp(delta) => self.ins(format!("%{new} = add {words} {state}, {delta}")),
            }
        }
        self.ins(format!("%{next} = add i64 {i}, {WIDTH}"));
        let end = self.expr(format!("icmp eq i64 %{next}, {count}"));
        self.ins(format!(
            "br i1 {end}, label %{done}, label %{body}, !llvm.loop !4"
        ));
        self.label(&done);
        let result = match op {
            WindowOp::Peaks => format!("%{total}"),
            WindowOp::Filter { .. } => {
                let lanes = if narrow {
                    self.expr(format!("zext {ty} %{total} to {words}"))
                } else {
                    format!("%{total}")
                };
                self.expr(format!(
                    "call i32 @llvm.vector.reduce.add.v64i32({words} {lanes})"
                ))
            }
        };
        self.ins(format!("ret i32 {result}"));
    }
}
