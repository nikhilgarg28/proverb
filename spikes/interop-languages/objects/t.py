"""python t.py <directory of the extension>: four threads that make and drop objects."""
import queue, sys, threading

sys.path.insert(0, sys.argv[1])
import p

passed_on = queue.SimpleQueue()


def work():
    for i in range(20000):
        x = p.Parser()
        x.feed(bytes(4096))
        if i % 100 == 0:
            passed_on.put(x)  # dropped by whoever takes it out
        if i % 100 == 50:
            try:
                passed_on.get_nowait()
            except queue.Empty:
                pass


threads = [threading.Thread(target=work) for _ in range(4)]
for t in threads:
    t.start()
for t in threads:
    t.join()
lock = "with" if sys._is_gil_enabled() else "without"
print(f"python {sys.version.split()[0]} {lock} the global lock, 4 threads:",
      "calls, overlapping, ended on another thread", p.stats())
