"""verdicts.py <base> <new>: compare what two compilers say about every example program.

Each argument is `<path of proverb>,<its sysroot>`. A program differs if the exit code or the lines
that name an error differ. Prints each difference and a count.
"""
import concurrent.futures as cf, glob, os, re, shutil, subprocess, sys, tempfile

def verdict(compiler, program):
    exe, sysroot = compiler
    cache = tempfile.mkdtemp()
    env = dict(os.environ, PROVERB_SYSROOT=sysroot, PROVERB_CACHE_DIR=cache)
    try:
        p = subprocess.run([exe, "check", "--threads", "1", program], env=env, capture_output=True, text=True, timeout=60)
        lines = [l.strip() for l in (p.stdout + p.stderr).splitlines() if re.match(r"error|\s*-->", l)]
        return p.returncode, lines
    except subprocess.TimeoutExpired:
        return "timeout", []
    finally:
        shutil.rmtree(cache, ignore_errors=True)

base, new = (a.split(",") for a in sys.argv[1:3])
programs = sorted(glob.glob("litmus/**/*.prvb", recursive=True) + glob.glob("compiler/crates/testkit/tests/source-runs/*.prvb"))
with cf.ThreadPoolExecutor(os.cpu_count()) as pool:
    both = zip(programs, pool.map(lambda p: verdict(base, p), programs), pool.map(lambda p: verdict(new, p), programs))
    different = 0
    for program, a, b in both:
        if a != b:
            different += 1
            print(program, "\n  base:", a[0], a[1][:2], "\n  new: ", b[0], b[1][:2])
print(len(programs), "programs,", different, "different")
