//! VBMI indexes two 64-byte registers by seven low bits. Select
//! the correct half with the original high bit, including non-ASCII data.
use super::Lower;
use proverb_codegen::optimize::DenseMap;

fn vector(bytes: &[u8]) -> String {
    let data = bytes
        .iter()
        .map(|n| format!("i8 {n}"))
        .collect::<Vec<_>>()
        .join(", ");
    format!("<64 x i8> <{data}>")
}

impl Lower<'_> {
    fn permute(&mut self, values: &[u8; 256], b: &str) -> String {
        let mut half = |data: &[u8]| {
            if data.iter().all(|n| *n == data[0]) {
                return format!("<64 x i8> splat (i8 {})", data[0]);
            }
            let v = self.expr(format!(
                "call <64 x i8> @llvm.x86.avx512.vpermi2var.qi.512({}, <64 x i8> {b}, {})",
                vector(&data[..64]),
                vector(&data[64..])
            ));
            format!("<64 x i8> {v}")
        };
        let lo = half(&values[..128]);
        let hi = half(&values[128..]);
        let high = self.expr(format!("icmp slt <64 x i8> {b}, zeroinitializer"));
        self.expr(format!("select <64 x i1> {high}, {hi}, {lo}"))
    }

    pub(super) fn dense_map(&mut self, map: &DenseMap) {
        let src = self.locals[map.input.0].clone();
        let dst = self.locals[map.output.0].clone();
        let n = self.expr(format!(
            "load i32, ptr {}, align 1",
            self.locals[map.count.0]
        ));
        let len = self.expr(format!("zext i32 {n} to i64"));
        let end = self.expr(format!("and i64 {len}, -64"));
        let full = self.expr(format!("icmp ne i64 {end}, 0"));
        // Check actual addresses. No implicit noalias promise. If the
        // destination overlaps later reads, retain forward byte order.
        let from = self.expr(format!("ptrtoint ptr {src} to i64"));
        let to = self.expr(format!("ptrtoint ptr {dst} to i64"));
        let diff = self.expr(format!("sub i64 {to}, {from}"));
        let safe = self.expr(format!("icmp uge i64 {diff}, {len}"));
        let check = self.id();
        let partial = self.id();
        let fallback = self.id();
        let scalar = self.id();
        let pre = self.id();
        let body = self.id();
        let done = self.id();
        let tail = self.id();
        self.ins(format!(
            "br i1 {safe}, label %{check}, label %{fallback}, !prof !10"
        ));
        self.label(&check);
        self.ins(format!("br i1 {full}, label %{pre}, label %{tail}"));
        self.label(&pre);
        self.jump(&body);
        self.label(&body);
        let next = self.id();
        let i = self.expr(format!("phi i64 [0, %{pre}], [%{next}, %{body}]"));
        let p = self.expr(format!("getelementptr i8, ptr {src}, i64 {i}"));
        let b = self.expr(format!("load <64 x i8>, ptr {p}, align 1"));
        let result = self.permute(&map.values, &b);
        let out = self.expr(format!("getelementptr i8, ptr {dst}, i64 {i}"));
        self.ins(format!("store <64 x i8> {result}, ptr {out}, align 1"));
        self.ins(format!("%{next} = add i64 {i}, 64"));
        let more = self.expr(format!("icmp ult i64 %{next}, {end}"));
        self.ins(format!(
            "br i1 {more}, label %{body}, label %{tail}, !llvm.loop !6"
        ));
        self.label(&tail);
        // Only 1..63 live bytes reach the shift. Mask both memory
        // operations. Padding is neither readable nor writable by contract.
        let rem = self.expr(format!("and i64 {len}, 63"));
        let any = self.expr(format!("icmp ne i64 {rem}, 0"));
        self.ins(format!("br i1 {any}, label %{partial}, label %{done}"));
        self.label(&partial);
        let bit = self.expr(format!("shl i64 1, {rem}"));
        let bits = self.expr(format!("sub i64 {bit}, 1"));
        let mask = self.expr(format!("bitcast i64 {bits} to <64 x i1>"));
        let p = self.expr(format!("getelementptr i8, ptr {src}, i64 {end}"));
        let b = self.expr(format!("call <64 x i8> @llvm.masked.load.v64i8.p0(ptr {p}, i32 1, <64 x i1> {mask}, <64 x i8> zeroinitializer)"));
        let result = self.permute(&map.values, &b);
        let out = self.expr(format!("getelementptr i8, ptr {dst}, i64 {end}"));
        self.ins(format!("call void @llvm.masked.store.v64i8.p0(<64 x i8> {result}, ptr {out}, i32 1, <64 x i1> {mask})"));
        self.jump(&done);
        // Here 0 <= dst - src < len, hence len is positive. Reuse the
        // same total function. The next read can observe this store.
        self.label(&fallback);
        self.jump(&scalar);
        self.label(&scalar);
        let next = self.id();
        let i = self.expr(format!("phi i64 [0, %{fallback}], [%{next}, %{scalar}]"));
        let p = self.expr(format!("getelementptr i8, ptr {src}, i64 {i}"));
        let b = self.expr(format!("load i8, ptr {p}, align 1"));
        let lane = self.expr(format!(
            "insertelement <64 x i8> zeroinitializer, i8 {b}, i64 0"
        ));
        let result = self.permute(&map.values, &lane);
        let result = self.expr(format!("extractelement <64 x i8> {result}, i64 0"));
        let out = self.expr(format!("getelementptr i8, ptr {dst}, i64 {i}"));
        self.ins(format!("store i8 {result}, ptr {out}, align 1"));
        self.ins(format!("%{next} = add i64 {i}, 1"));
        let more = self.expr(format!("icmp ult i64 %{next}, {len}"));
        self.ins(format!(
            "br i1 {more}, label %{scalar}, label %{done}, !llvm.loop !4"
        ));
        self.label(&done);
    }
}
