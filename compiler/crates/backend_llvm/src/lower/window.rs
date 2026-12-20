//! Output lane j describes the window ending at sample j, including
//! windows that cross a block boundary. Partial blocks run once on exit.
use super::{Lower, WIDTH, vector};
use crate::tuning::WindowSource;
use proverb_codegen::optimize::{Input, Projection, Step, WindowOp};
use std::collections::BTreeMap;

enum Advance {
    Affine(Step),
    Ramp(String),
}

fn splat(bits: usize, k: u32) -> String {
    format!("<{}>", vec![format!("i{bits} {k}"); WIDTH].join(", "))
}

pub(super) fn indices(f: impl Fn(usize) -> usize) -> String {
    vector(&std::array::from_fn::<_, WIDTH, _>(|j| f(j) as u32))
}

impl Lower<'_> {
    // A caller only owns the declared extent. Load exactly len elements
    // and fill the remaining lanes with zeros. Generated streams can
    // instead advance the whole register since their state cannot escape.
    pub(super) fn window_samples(
        &mut self,
        source: WindowSource<'_>,
        at: &str,
        state: Option<String>,
        len: usize,
        bits: usize,
    ) -> String {
        let narrow = bits == 16;
        let ty = format!("<{WIDTH} x i{bits}>");
        let words = format!("<{WIDTH} x i32>");
        let (raw, projection) = match source {
            WindowSource::Affine(_, _, shift) => {
                (state.unwrap(), Some(Projection::ShiftRight(shift)))
            }
            WindowSource::Samples(s) => {
                let mut raw = self.sample_input(s.input, at, len, state);
                if len < WIDTH && !matches!(s.input, Input::Ramp(_)) {
                    let elem = if s.projection.is_none() { "i8" } else { "i32" };
                    let short = format!("<{len} x {elem}>");
                    let mask = indices(|j| j.min(len));
                    raw = self.expr(format!(
                        "shufflevector {short} {raw}, {short} zeroinitializer, {words} {mask}"
                    ));
                }
                (raw, s.projection)
            }
        };
        match projection {
            // Little-endian x86 puts the high half at index 2*j+1.
            // Gather before shifting to let LLVM select VPERMT2W.
            Some(Projection::ShiftRight(k)) if narrow && (24..32).contains(&k) => {
                let halves = format!("<{} x i16>", 2 * WIDTH);
                let x = self.expr(format!("bitcast {words} {raw} to {halves}"));
                let indices = vector(&std::array::from_fn::<_, WIDTH, _>(|j| (2 * j + 1) as u32));
                let high = self.expr(format!(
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
                    format!("trunc {words} {} to {ty}", self.expr(v))
                } else {
                    v
                }
            }
            None if bits == 8 => format!("or {ty} {raw}, zeroinitializer"),
            None => format!("zext <{WIDTH} x i8> {raw} to {ty}"),
        }
    }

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
        // Shared bytes are already addressable. Issue overlapping loads
        // for real outputs only. For peaks, compute count-1 real edges
        // and seed the incoming rise bit with zero.
        let direct =
            matches!(source, WindowSource::Samples(s) if matches!(s.input,Input::Bytes(_)));
        let offset = if direct {
            match op {
                WindowOp::Peaks => 1,
                WindowOp::Filter { weights, .. } => weights.len() - 1,
            }
        } else {
            0
        };
        let count = count - offset as u64;
        let bits = if direct && matches!(op, WindowOp::Peaks) {
            8
        } else if narrow {
            16
        } else {
            32
        };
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
        let prev = if direct {
            None
        } else {
            let prior = if matches!(op, WindowOp::Peaks) {
                splat(bits, u32::MAX)
            } else {
                "zeroinitializer".to_owned()
            };
            Some(self.expr(format!("phi {ty} [{prior}, %{pre}], [%{last}, %{body}]")))
        };
        let tail = (count % WIDTH as u64) as usize;
        let full = count - tail as u64;
        let mask = self.id();
        let (acc, control) = match op {
            WindowOp::Peaks => (
                self.expr(format!("phi i32 [0, %{pre}], [%{total}, %{body}]")),
                self.expr(format!("phi i64 [0, %{pre}], [%{mask}, %{body}]")),
            ),
            WindowOp::Filter { weights, .. } => {
                let valid = u64::MAX << (weights.len() - 1);
                (
                    self.expr(format!(
                        "phi {ty} [zeroinitializer, %{pre}], [%{total}, %{body}]"
                    )),
                    if direct {
                        String::new()
                    } else {
                        self.expr(format!("phi i64 [{valid}, %{pre}], [-1, %{body}]"))
                    },
                )
            }
        };
        let at = if direct {
            self.expr(format!("add i64 {i}, {offset}"))
        } else {
            i.clone()
        };
        let sample = self.window_samples(
            source,
            &at,
            stream.as_ref().map(|s| s.0.clone()),
            WIDTH,
            bits,
        );
        self.ins(format!("%{last} = {sample}"));

        // The same block computes a full iteration and the optional tail.
        // Both consume the previous samples and, for peaks, the last rise.
        let block = |l: &mut Self, prev: Option<&str>, current: &str, acc: &str, tail: usize| {
            let lag = |l: &mut Self, k: usize| {
                if k == 0 {
                    return current.to_owned();
                }
                if direct {
                    let (pos, len) = if tail == 0 {
                        (l.expr(format!("add i64 {i}, {}", offset - k)), WIDTH)
                    } else {
                        ((full + (offset - k) as u64).to_string(), tail)
                    };
                    let sample = l.window_samples(source, &pos, None, len, bits);
                    return l.expr(sample);
                }
                let prev = prev.expect("generated or projected stream");
                let mask = indices(|j| WIDTH + j - k);
                l.expr(format!(
                    "shufflevector {ty} {prev}, {ty} {current}, {words} {mask}"
                ))
            };
            match op {
                WindowOp::Peaks => {
                    // A synthetic unsigned maximum suppresses the first rise.
                    let left = lag(l, 1);
                    let rise = l.expr(format!("icmp ugt {ty} {current}, {left}"));
                    let packed = format!("bitcast <{WIDTH} x i1> {rise} to i64");
                    let (now, carry) = if tail == 0 {
                        l.ins(format!("%{mask} = {packed}"));
                        (format!("%{mask}"), control.clone())
                    } else {
                        (l.expr(packed), format!("%{mask}"))
                    };
                    let before = l.expr(format!(
                        "call i64 @llvm.fshl.i64(i64 {now}, i64 {carry}, i64 1)"
                    ));
                    let not = l.expr(format!("xor i64 {now}, -1"));
                    let mut ends = l.expr(format!("and i64 {not}, {before}"));
                    if tail != 0 {
                        // Never append a fictitious fall after the final sample.
                        ends = l.expr(format!("and i64 {ends}, {}", (1u64 << tail) - 1));
                    }
                    let pop = l.expr(format!("call i64 @llvm.ctpop.i64(i64 {ends})"));
                    let add = l.expr(format!("trunc i64 {pop} to i32"));
                    format!("add i32 {acc}, {add}")
                }
                WindowOp::Filter { weights, shift } => {
                    let mut grouped = BTreeMap::new();
                    for (k, &w) in weights.iter().rev().enumerate() {
                        if w == 0 {
                            continue;
                        }
                        let mut v = lag(l, k);
                        if let Some(old) = grouped.remove(&w) {
                            v = l.expr(format!("add {ty} {old}, {v}"));
                        }
                        grouped.insert(w, v);
                    }
                    let scaled = l.weighted(grouped, bits, *shift);
                    let add = if direct {
                        scaled
                    } else if tail != 0 {
                        let valid = indices(|j| if j < tail { j } else { WIDTH });
                        l.expr(format!(
                            "shufflevector {ty} {scaled}, {ty} zeroinitializer, {words} {valid}"
                        ))
                    } else {
                        l.first_lanes(&scaled, &control, bits)
                    };
                    format!("add {ty} {acc}, {add}")
                }
            }
        };
        let update = block(self, prev.as_deref(), &format!("%{last}"), &acc, 0);
        self.ins(format!("%{total} = {update}"));
        let advanced = stream.map(|(state, new, advance)| {
            match advance {
                Advance::Affine(step) => self.advance(&state, &new, step),
                Advance::Ramp(delta) => self.ins(format!("%{new} = add {words} {state}, {delta}")),
            }
            format!("%{new}")
        });
        self.ins(format!("%{next} = add i64 {i}, {WIDTH}"));
        let end = self.expr(format!("icmp eq i64 %{next}, {full}"));
        // Direct byte comparisons produce one mask per block. Expose
        // independent loads, compares and counts across adjacent blocks.
        let hint = if direct
            && matches!(op, WindowOp::Peaks)
            && matches!(
                self.strategy.policy,
                super::LoopPolicy::Avx512 { bytes: true, .. }
            )
            && full.is_multiple_of(8 * WIDTH as u64)
        {
            8
        } else {
            4
        };
        self.ins(format!(
            "br i1 {end}, label %{done}, label %{body}, !llvm.loop !{hint}"
        ));
        self.label(&done);
        let mut sum = format!("%{total}");
        if tail != 0 {
            let sample = self.window_samples(
                source,
                &(full + offset as u64).to_string(),
                advanced,
                tail,
                bits,
            );
            let current = self.expr(sample);
            let update = block(self, Some(&format!("%{last}")), &current, &sum, tail);
            sum = self.expr(update);
        }
        if matches!(op, WindowOp::Filter { .. }) {
            if narrow {
                sum = self.expr(format!("zext {ty} {sum} to {words}"));
            }
            sum = self.expr(format!(
                "call i32 @llvm.vector.reduce.add.v64i32({words} {sum})"
            ));
        }
        self.ins(format!("ret i32 {sum}"));
    }

    // At most six leading lanes need suppression. Split before the
    // select so LLVM can leave the upper register completely unmasked.
    fn first_lanes(&mut self, scaled: &str, control: &str, bits: usize) -> String {
        let ty = format!("<{WIDTH} x i{bits}>");
        let half = format!("<32 x i{bits}>");
        let mask = self.expr(format!("trunc i64 {control} to i32"));
        let flags = self.expr(format!("bitcast i32 {mask} to <32 x i1>"));
        let mut extract = |first| {
            let range = vector(&(first..first + 32u32).collect::<Vec<_>>());
            self.expr(format!(
                "shufflevector {ty} {scaled}, {ty} poison, <32 x i32> {range}"
            ))
        };
        let lo = extract(0);
        let hi = extract(32);
        let masked = self.expr(format!(
            "select <32 x i1> {flags}, {half} {lo}, {half} zeroinitializer"
        ));
        self.expr(format!(
            "shufflevector {half} {masked}, {half} {hi}, <{WIDTH} x i32> {}",
            indices(|j| j)
        ))
    }

    pub(super) fn weighted(
        &mut self,
        mut groups: BTreeMap<u32, String>,
        bits: usize,
        shift: u32,
    ) -> String {
        let ty = format!("<{WIDTH} x i{bits}>");
        // When x, y and x+y are present, add the last group's samples
        // to both smaller groups. This saves a multiply without growing
        // the positive weighted sum or changing modular semantics.
        let keys: Vec<_> = groups.keys().copied().collect();
        for &z in keys.iter().rev() {
            if let Some(&x) = keys
                .iter()
                .find(|&&x| x < z && x < z - x && groups.contains_key(&(z - x)))
            {
                let part = groups.remove(&z).unwrap();
                for k in [x, z - x] {
                    let term = groups.get_mut(&k).unwrap();
                    *term = self.expr(format!("add {ty} {term}, {part}"));
                }
            }
        }
        let mut sum = None;
        for (k, v) in groups {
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
        self.expr(format!(
            "lshr {ty} {}, {}",
            sum.unwrap(),
            splat(bits, shift)
        ))
    }
}
