'use strict';
// bufferutil over the WebAssembly build. What is lent is copied in, and what
// `&mut` changed is copied out, so no JavaScript buffer is ever aliased.
const { readFileSync } = require('fs');
const { join } = require('path');
const c = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(join(__dirname, 'hosted.wasm')))).exports;
let view = new Uint8Array(c.memory.buffer);
let calls = 0;
const take = (n) => {
  const at = c.take(n);
  if (at === 0) throw new RangeError('out of WebAssembly memory');
  if (view.buffer !== c.memory.buffer) view = new Uint8Array(c.memory.buffer);
  return at;
};
const run = (source, mask, output) => {
  calls++;
  const mark = c.mark();
  try {
    const data = take(source.length), key = take(mask.length);
    view.set(source, data);
    view.set(mask, key);
    c.mask_in_place(data, source.length, key, mask.length);
    output.set(view.subarray(data, data + source.length));
  } finally { c.release(mark); }
};
module.exports = {
  mask: (source, mask, output, offset, length) => run(source.subarray(0, length), mask, output.subarray(offset, offset + length)),
  unmask: (buffer, mask) => run(buffer, mask, buffer),
};
if (process.env.COUNT) process.on('exit', () => console.log('native calls', calls));
