p='/tmp/gen/rfc/0150.md'
s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
r("while true {\n    match turns","loop {\n    match turns")
r("Each step is measured by its slowest 1%","""Step 5 is tested with a source that is always ready beside others that are so now and then, with a fiber that finds a message at every `recv` beside one that sleeps, in one scheduler and in a scheduler that itself runs in a fiber, and with a request to stop that comes while a fiber lets the others run. Each wait must end after no more turns of the others than the rules allow.

Each step is measured by its slowest 1%""")
open(p,'w').write(s)
