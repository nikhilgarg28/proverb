'use strict';
// node w.js <addon>: four threads, each with its own objects only.
const { Worker, isMainThread, workerData } = require('worker_threads');
const path = isMainThread ? process.argv[2] : workerData;
const m = require(path);
const work = () => {
  const data = Buffer.alloc(4096, 3);
  for (let i = 0; i < 20000; i++) m.feed(m.mk(), data);
};
if (isMainThread) {
  let left = 3;
  const done = () => --left || console.log('node, 4 threads: calls, overlapping, ended on another thread', m.stats());
  for (let i = 0; i < 3; i++) new Worker(__filename, { workerData: path }).on('exit', done);
  work();
} else work();
