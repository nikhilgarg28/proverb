//! Exact blocks of 64 input words. No tail reads or materialized stream.
use super::{Lower, vector};
use crate::tuning::{Mapping, Source, WIDTH};

impl Lower<'_> {
    pub(super) fn threshold(&mut self, source: Source<'_>, op: Mapping, count: u64) {
        let pre = self.id();
        let body = self.id();
        let done = self.id();
        self.jump(&pre);
        self.label(&pre);
        let init = match source {
            Source::Words(_) => None,
            Source::Affine(fill, seed) => Some(self.affine_start(fill, seed)),
        };
        // Use the first predicate as its own predecessor, so item zero
        // contributes nothing. The highest bit carries into the next block.
        let carry = if let Mapping::Changes(cut) = op {
            let first = match source {
                Source::Words(id) => {
                    self.expr(format!("load i32, ptr {}, align 1", self.locals[id.0]))
                }
                Source::Affine(..) => self.expr(format!(
                    "extractelement <64 x i32> {}, i32 0",
                    init.as_ref().unwrap().0[0]
                )),
            };
            let test = self.expr(format!("icmp uge i32 {first}, {cut}"));
            Some(self.expr(format!("sext i1 {test} to i64")))
        } else {
            None
        };
        self.jump(&body);
        self.label(&body);
        let next = self.id();
        let i = self.expr(format!("phi i64 [0, %{pre}], [%{next}, %{body}]"));
        let state = init.map(|(start, jump)| {
            let new = self.id();
            let current = self.expr(format!(
                "phi <64 x i32> [{}, %{pre}], [%{new}, %{body}]",
                start[0]
            ));
            (current, new, jump)
        });
        let load = |l: &mut Self| match source {
            Source::Words(id) => {
                let addr = l.expr(format!(
                    "getelementptr i32, ptr {}, i64 {i}",
                    l.locals[id.0]
                ));
                l.expr(format!("load <64 x i32>, ptr {addr}, align 1"))
            }
            Source::Affine(..) => state.as_ref().unwrap().0.clone(),
        };
        let sums = match op {
            Mapping::Permute { shift, weights } => {
                let mut sums = Vec::new();
                for _ in 0..4 {
                    let new = self.id();
                    let acc = self.expr(format!(
                        "phi <16 x i32> [zeroinitializer, %{pre}], [%{new}, %{body}]"
                    ));
                    sums.push((new, acc));
                }
                let words = load(self);
                let indices = self.expr(format!(
                    "lshr <64 x i32> {words}, {}",
                    vector(&[shift; WIDTH])
                ));
                for (lane, (new, acc)) in sums.iter().enumerate() {
                    let index=self.expr(format!("call <16 x i32> @llvm.vector.extract.v16i32.v64i32(<64 x i32> {indices}, i64 {})",lane*16));
                    let term=self.expr(format!("call <16 x i32> @llvm.x86.avx512.permvar.si.512(<16 x i32> {}, <16 x i32> {index})",vector(&weights)));
                    self.ins(format!("%{new} = add <16 x i32> {acc}, {term}"));
                }
                sums.into_iter()
                    .map(|(n, _)| format!("%{n}"))
                    .collect::<Vec<_>>()
            }
            Mapping::Changes(cut) => {
                let bits = self.id();
                let prev = self.expr(format!(
                    "phi i64 [{}, %{pre}], [%{bits}, %{body}]",
                    carry.unwrap()
                ));
                let new = self.id();
                let acc = self.expr(format!("phi i32 [0, %{pre}], [%{new}, %{body}]"));
                let words = load(self);
                // Complementing both predicates preserves inequality. On
                // little-endian x86 bit zero corresponds to the first lane.
                let mask = self.expr(format!(
                    "icmp uge <64 x i32> {words}, {}",
                    vector(&[cut; WIDTH])
                ));
                self.ins(format!("%{bits} = bitcast <64 x i1> {mask} to i64"));
                let shifted = self.expr(format!(
                    "call i64 @llvm.fshl.i64(i64 %{bits}, i64 {prev}, i64 1)"
                ));
                let changes = self.expr(format!("xor i64 {shifted}, %{bits}"));
                let ones = self.expr(format!("call i64 @llvm.ctpop.i64(i64 {changes})"));
                let amount = self.expr(format!("trunc i64 {ones} to i32"));
                self.ins(format!("%{new} = add i32 {acc}, {amount}"));
                vec![format!("%{new}")]
            }
        };
        if let Some((current, new, jump)) = state {
            self.advance(&current, &new, jump);
        }
        self.ins(format!("%{next} = add i64 {i}, {WIDTH}"));
        let end = self.expr(format!("icmp eq i64 %{next}, {count}"));
        self.ins(format!(
            "br i1 {end}, label %{done}, label %{body}, !llvm.loop !4"
        ));
        self.label(&done);
        let total = match sums.as_slice() {
            [sum] => sum.clone(),
            [a, b, c, d] => {
                let x = self.expr(format!("add <16 x i32> {a}, {b}"));
                let y = self.expr(format!("add <16 x i32> {c}, {d}"));
                let z = self.expr(format!("add <16 x i32> {x}, {y}"));
                self.expr(format!(
                    "call i32 @llvm.vector.reduce.add.v16i32(<16 x i32> {z})"
                ))
            }
            _ => unreachable!(),
        };
        self.ins(format!("ret i32 {total}"));
    }
}
