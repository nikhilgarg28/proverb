; Standalone native LLVM control. Include the zero first difference, so the
; whole loop covers 512 vectors. Only the top byte of each input contributes.
target triple = "x86_64-unknown-linux-gnu"

declare <8 x i64> @llvm.x86.avx512.psad.bw.512(<64 x i8>, <64 x i8>)
declare i64 @llvm.vector.reduce.add.v8i64(<8 x i64>)

define i32 @bench(i32 %n) {
entry:
  %v = insertelement <16 x i32> poison, i32 %n, i32 0
  %seed = shufflevector <16 x i32> %v, <16 x i32> poison, <16 x i32> zeroinitializer
  %initial = mul <16 x i32> %seed, <i32 0, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 8, i32 9, i32 10, i32 11, i32 12, i32 13, i32 14, i32 15>
  %inc = shl i32 %n, 4
  %inc0 = insertelement <16 x i32> poison, i32 %inc, i32 0
  %delta = shufflevector <16 x i32> %inc0, <16 x i32> poison, <16 x i32> zeroinitializer
  br label %loop

loop:
  %i = phi i32 [0, %entry], [%j, %loop]
  %x = phi <16 x i32> [%initial, %entry], [%next, %loop]
  %prev = phi <16 x i32> [zeroinitializer, %entry], [%bytes, %loop]
  %acc = phi <8 x i64> [zeroinitializer, %entry], [%sum, %loop]
  %next = add <16 x i32> %x, %delta
  %bytes = lshr <16 x i32> %x, <i32 24, i32 24, i32 24, i32 24, i32 24, i32 24, i32 24, i32 24, i32 24, i32 24, i32 24, i32 24, i32 24, i32 24, i32 24, i32 24>
  %neighbors = shufflevector <16 x i32> %prev, <16 x i32> %bytes, <16 x i32> <i32 15, i32 16, i32 17, i32 18, i32 19, i32 20, i32 21, i32 22, i32 23, i32 24, i32 25, i32 26, i32 27, i32 28, i32 29, i32 30>
  %a = bitcast <16 x i32> %bytes to <64 x i8>
  %b = bitcast <16 x i32> %neighbors to <64 x i8>
  %partial = call <8 x i64> @llvm.x86.avx512.psad.bw.512(<64 x i8> %a, <64 x i8> %b)
  %sum = add <8 x i64> %acc, %partial
  %j = add i32 %i, 1
  %more = icmp ult i32 %j, 512
  br i1 %more, label %loop, label %done, !llvm.loop !0

done:
  %total = call i64 @llvm.vector.reduce.add.v8i64(<8 x i64> %sum)
  %result = trunc i64 %total to i32
  ret i32 %result
}

!0 = distinct !{!0, !1}
!1 = !{!"llvm.loop.unroll.count", i32 4}
