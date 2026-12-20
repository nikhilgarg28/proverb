//! Fixed-width selection for a closed shared scan. The active mask keeps
//! the tail within the logical prefix, including predicates matching zero.
use super::Lower;
use proverb_codegen::optimize::{Predicate, Scan};
use proverb_erase::LocalId;

impl Lower<'_> {
    fn scan_bytes(&mut self, input: LocalId, at: &str, active: Option<&str>) -> String {
        let p = self.expr(format!(
            "getelementptr i8, ptr {}, i64 {at}",
            self.locals[input.0]
        ));
        if let Some(mask) = active {
            self.expr(format!("call <64 x i8> @llvm.masked.load.v64i8.p0(ptr {p}, i32 1, <64 x i1> {mask}, <64 x i8> zeroinitializer)"))
        } else {
            self.expr(format!("load <64 x i8>, ptr {p}, align 1"))
        }
    }
    fn scan_mask(&mut self, scan: &Scan, at: &str, tail: Option<&str>) -> String {
        let active = tail.map(|bits| self.expr(format!("bitcast i64 {bits} to <64 x i1>")));
        let x = self.scan_bytes(scan.input, at, active.as_deref());
        let mask = match &scan.predicate {
            Predicate::Different(b) => {
                let y = self.scan_bytes(*b, at, active.as_deref());
                self.expr(format!("icmp ne <64 x i8> {x}, {y}"))
            }
            Predicate::Ranges(ranges) => {
                let mut result = None;
                for range in ranges {
                    let (lo, hi) = (range.lo, range.hi);
                    let x = if range.set == 0 {
                        x.clone()
                    } else {
                        self.expr(format!("or <64 x i8> {x}, splat (i8 {})", range.set))
                    };
                    let test = if lo == hi {
                        self.expr(format!("icmp eq <64 x i8> {x}, splat (i8 {lo})"))
                    } else {
                        let diff = self.expr(format!("sub <64 x i8> {x}, splat (i8 {lo})"));
                        self.expr(format!("icmp ule <64 x i8> {diff}, splat (i8 {})", hi - lo))
                    };
                    result = Some(if let Some(prev) = result {
                        self.expr(format!("or <64 x i1> {prev}, {test}"))
                    } else {
                        test
                    });
                }
                result.unwrap()
            }
        };
        let bits = self.expr(format!("bitcast <64 x i1> {mask} to i64"));
        if let Some(tail) = tail {
            self.expr(format!("and i64 {bits}, {tail}"))
        } else {
            bits
        }
    }
    pub(super) fn scan(&mut self, scan: &Scan) {
        let n = self.expr(format!(
            "load i32, ptr {}, align 1",
            self.locals[scan.length.0]
        ));
        self.ins(format!("%len = zext i32 {n} to i64"));
        self.ins("%full = and i64 %len, -64");
        self.ins("%has = icmp ne i64 %full, 0");
        self.ins("br i1 %has, label %scan, label %rest");
        self.label("scan");
        self.ins("%pos = phi i64 [0, %entry], [%next, %step]");
        if scan.count {
            self.ins("%sum = phi i64 [0, %entry], [%more, %step]")
        }
        let bits = self.scan_mask(scan, "%pos", None);
        if scan.count {
            self.ins(format!("%ones = call i64 @llvm.ctpop.i64(i64 {bits})"));
            self.ins("%more = add i64 %sum, %ones");
            self.jump("step");
        } else {
            self.ins(format!("%found = icmp ne i64 {bits}, 0"));
            self.ins("br i1 %found, label %hit, label %step");
            self.label("hit");
            self.ins(format!(
                "%bit = call i64 @llvm.cttz.i64(i64 {bits}, i1 true)"
            ));
            self.ins("%index = add i64 %pos, %bit");
            self.ins("%answer = trunc i64 %index to i32");
            self.ins("ret i32 %answer");
        }
        self.label("step");
        self.ins("%next = add i64 %pos, 64");
        self.ins("%done = icmp eq i64 %next, %full");
        self.ins("br i1 %done, label %rest, label %scan");
        self.label("rest");
        if scan.count {
            self.ins("%prior = phi i64 [0, %entry], [%more, %step]")
        }
        // 0..63, so both the shift and the first-hit sentinel are defined.
        self.ins("%rem = and i64 %len, 63");
        self.ins("%stop = shl i64 1, %rem");
        self.ins("%active = sub i64 %stop, 1");
        let bits = self.scan_mask(scan, "%full", Some("%active"));
        if scan.count {
            self.ins(format!("%tail = call i64 @llvm.ctpop.i64(i64 {bits})"));
            self.ins("%total = add i64 %prior, %tail");
        } else {
            self.ins(format!("%terminated = or i64 {bits}, %stop"));
            self.ins("%first = call i64 @llvm.cttz.i64(i64 %terminated, i1 true)");
            self.ins("%total = add i64 %full, %first");
        }
        self.ins("%out = trunc i64 %total to i32");
        self.ins("ret i32 %out");
    }
}
