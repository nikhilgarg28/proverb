p='/tmp/gen/rfc/0150.md'
s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
r("- **Tokio** gives each task [128 operations](https://docs.rs/tokio/latest/tokio/task/coop/index.html) before it has to let others run.","- **Tokio** gives each task a [budget](https://docs.rs/tokio/latest/tokio/task/coop/index.html) of 128 operations (in version 1.55.0) before it has to let others run.")
open(p,'w').write(s)
p='/home/user/proverb/spec/150-proposed-waiting-and-fibers.md'
s=open(p).read()
r("""  never waits does not count and lets nobody run, whatever it lists: `try_take`, `try_lock`, and
  `get`, `set` and `replace` of a `LocalMutex`.
""","""  never waits does not count and lets nobody run, whatever it lists: `try_take`, `try_lock`, and
  the functions of a `LocalMutex`.
""")
open(p,'w').write(s)
