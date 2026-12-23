'use strict';
// node mask.js <original addon> <ported addon> <WebAssembly build>
const [original, ported, wasm] = process.argv.slice(2).map((p) => require(p));
const libs = { original, Proverb: ported, WebAssembly: wasm };
const key = Buffer.from([1, 200, 3, 77]);

let state = 1;
const random = (n) => (state = (state * 48271) % 2147483647) % n;
for (let i = 0; i < 30000; i++) {
  const source = Buffer.from(Array.from({ length: random(80) }, () => random(256)));
  const offset = random(9);
  const results = Object.values(libs).map((lib) => {
    const out = Buffer.alloc(source.length + offset);
    lib.mask(source, key, out, offset, source.length);
    return out.toString('hex');
  });
  if (new Set(results).size !== 1) throw new Error('mask: the answers differ');
}
console.log('mask: the same on 30,000 inputs');

for (const place of ['in place', 'copied'])
  for (const n of [64, 1024, 65536]) {
    const source = Buffer.alloc(n, 7);
    const out = place === 'copied' ? Buffer.alloc(n) : source;
    const best = {};
    for (let round = 0; round < 5; round++)
      for (const [name, lib] of Object.entries(libs)) {
        const calls = Math.ceil(1e7 / (n + 300));
        const start = process.hrtime.bigint();
        for (let i = 0; i < calls; i++) lib.mask(source, key, out, 0, n);
        const each = Number(process.hrtime.bigint() - start) / calls;
        best[name] = Math.min(best[name] ?? Infinity, each);
      }
    console.log(`  ${place}, ${n} bytes:`, Object.entries(best).map(([k, v]) => `${k} ${v.toFixed(0)} ns`).join(', '));
  }
