//! A pair of private rows with fixed zero endpoints. Store only halfwords
//! and consume the last pass directly in a wrapping word reduction.
use super::{Lower, WIDTH, vector, window::indices};
use crate::tuning::WindowSource;
use proverb_codegen::optimize::{Diffusion, Input};
use std::collections::BTreeMap;

impl Lower<'_> {
    fn row_ptr(&mut self, row: &str, at: &str) -> String {
        self.expr(format!("getelementptr i16, ptr {row}, i64 {at}"))
    }

    // The last store can overlap the preceding store. Its inputs are
    // always in a separate immutable row, so overlapping values agree.
    fn stencil_block(&mut self, d: &Diffusion, src: &str, at: &str, dst: Option<&str>) -> String {
        let ty = format!("<{WIDTH} x i16>");
        let mut grouped = BTreeMap::new();
        for (j, &w) in d.weights.iter().enumerate() {
            if w == 0 {
                continue;
            }
            let pos = self.expr(format!("add i64 {at}, {j}"));
            let ptr = self.row_ptr(src, &pos);
            let mut x = self.expr(format!("load {ty}, ptr {ptr}, align 2"));
            if let Some(old) = grouped.remove(&w) {
                x = self.expr(format!("add {ty} {x}, {old}"));
            }
            grouped.insert(w, x);
        }
        let pixels = self.weighted(grouped, 16, d.shift);
        if let Some(row) = dst {
            let center = self.expr(format!("add i64 {at}, 1"));
            let ptr = self.row_ptr(row, &center);
            self.ins(format!("store {ty} {pixels}, ptr {ptr}, align 2"));
        }
        pixels
    }

    pub(super) fn diffusion(&mut self, d: &Diffusion) {
        let width = WIDTH as u64;
        let words = format!("<{WIDTH} x i32>");
        let ty = format!("<{WIDTH} x i16>");
        let a = self.expr(format!("alloca i16, i64 {}, align 64", d.count));
        let b = self.expr(format!("alloca i16, i64 {}, align 64", d.count));
        let pre = self.id();
        let fill = self.id();
        let init = self.id();
        self.jump(&pre);
        self.label(&pre);
        let ramp = if let Input::Ramp(stride) = d.input.input {
            Some(self.ramp_start(stride, WIDTH))
        } else {
            None
        };
        self.jump(&fill);
        self.label(&fill);
        let next = self.id();
        let i = self.expr(format!("phi i64 [0, %{pre}], [%{next}, %{fill}]"));
        let raw = ramp.map(|(start, delta)| {
            let step = self.id();
            let state = self.expr(format!("phi {words} [{start}, %{pre}], [%{step}, %{fill}]"));
            self.ins(format!("%{step} = add {words} {state}, {delta}"));
            (state, format!("%{step}"))
        });
        let source = WindowSource::Samples(d.input);
        let sample = self.window_samples(source, &i, raw.as_ref().map(|v| v.0.clone()), WIDTH, 16);
        let value = self.expr(sample);
        let ptr = self.row_ptr(&a, &i);
        self.ins(format!("store {ty} {value}, ptr {ptr}, align 2"));
        let rem = d.count % width;
        self.ins(format!("%{next} = add i64 {i}, {width}"));
        let stop = self.expr(format!("icmp eq i64 %{next}, {}", d.count - rem));
        self.ins(format!(
            "br i1 {stop}, label %{init}, label %{fill}, !llvm.loop !4"
        ));
        self.label(&init);
        if rem != 0 {
            let at = (d.count - rem).to_string();
            let sample = self.window_samples(source, &at, raw.map(|v| v.1), rem as usize, 16);
            let block = self.expr(sample);
            let mask = vector(&(0..rem as u32).collect::<Vec<_>>());
            let tail = self.expr(format!(
                "shufflevector {ty} {block}, {ty} poison, <{rem} x i32> {mask}"
            ));
            let ptr = self.row_ptr(&a, &at);
            self.ins(format!("store <{rem} x i16> {tail}, ptr {ptr}, align 2"));
        }
        for row in [&a, &b] {
            let end = self.row_ptr(row, &(d.count - 1).to_string());
            for addr in [row, &end] {
                self.ins(format!("store i16 0, ptr {addr}, align 2"));
            }
        }
        let passes = self.id();
        let latch = self.id();
        let reduce = self.id();
        let done = self.id();
        self.jump(&passes);
        self.label(&passes);
        let pass = self.id();
        let from = self.id();
        let to = self.id();
        let left = self.expr(format!(
            "phi i64 [{}, %{init}], [%{pass}, %{latch}]",
            d.passes - 1
        ));
        self.ins(format!(
            "%{from} = phi ptr [{a}, %{init}], [%{to}, %{latch}]"
        ));
        self.ins(format!(
            "%{to} = phi ptr [{b}, %{init}], [%{from}, %{latch}]"
        ));
        let from = format!("%{from}");
        let to = format!("%{to}");
        let n = d.count - 2;
        let extra = n % width;
        // Emit one loop for the first passes and a second loop that
        // accumulates the last pass without storing it back to memory.
        for last in [false, true] {
            let (entry, exit, src, dst) = if last {
                (&reduce, &done, &to, None)
            } else {
                (&passes, &latch, &from, Some(to.as_str()))
            };
            let body = self.id();
            let next = self.id();
            let total = self.id();
            self.jump(&body);
            self.label(&body);
            let i = self.expr(format!("phi i64 [0, %{entry}], [%{next}, %{body}]"));
            let acc = last.then(|| {
                self.expr(format!(
                    "phi {words} [zeroinitializer, %{entry}], [%{total}, %{body}]"
                ))
            });
            let pixels = self.stencil_block(d, src, &i, dst);
            if let Some(acc) = acc {
                let wide = self.expr(format!("zext {ty} {pixels} to {words}"));
                self.ins(format!("%{total} = add {words} {acc}, {wide}"));
            }
            self.ins(format!("%{next} = add i64 {i}, {width}"));
            let end = self.expr(format!("icmp eq i64 %{next}, {}", n - extra));
            self.ins(format!(
                "br i1 {end}, label %{exit}, label %{body}, !llvm.loop !4"
            ));
            self.label(exit);
            let mut sum = format!("%{total}");
            if extra != 0 {
                let tail = self.stencil_block(d, src, &(n - width).to_string(), dst);
                if last {
                    let mask = indices(|j| if j < WIDTH - extra as usize { WIDTH } else { j });
                    let valid = self.expr(format!(
                        "shufflevector {ty} {tail}, {ty} zeroinitializer, {words} {mask}"
                    ));
                    let wide = self.expr(format!("zext {ty} {valid} to {words}"));
                    sum = self.expr(format!("add {words} {sum}, {wide}"));
                }
            }
            if last {
                let out = self.expr(format!(
                    "call i32 @llvm.vector.reduce.add.v64i32({words} {sum})"
                ));
                self.ins(format!("ret i32 {out}"));
            } else {
                self.ins(format!("%{pass} = sub i64 {left}, 1"));
                let end = self.expr(format!("icmp eq i64 %{pass}, 0"));
                self.ins(format!(
                    "br i1 {end}, label %{reduce}, label %{passes}, !llvm.loop !4"
                ));
                self.label(&reduce);
            }
        }
    }
}
