import textwrap
def sub(p,pairs):
    s=open(p).read()
    for a,b in pairs:
        assert s.count(a)==1,(p,s.count(a),a[:90]); s=s.replace(a,b)
    open(p,'w').write(s)
def w(t): return '\n'.join(textwrap.wrap(' '.join(t.split()),98,break_long_words=False,break_on_hyphens=False))+'\n'
p='/home/user/proverb/spec/151-proposed-runtimes-and-io.md'
s=open(p).read()
a=s.index("The `drop` of a file, a connection, a listener or anything else of std that is open closes it."); b=s.index("An error that matters, as a file system may report one late,")
s=s[:a]+w("""The `drop` of a file, a connection, a listener or anything else of std that is open closes it. It
lists `&mut Suspend`. It is not a wait that a request to stop can end (`cancel.report`): it returns
when the closing is done, also in a fiber or a thread that was cancelled before, or is cancelled
meanwhile. It gives no error.""")+"\n"+w("""When it begins, no operation of the program uses the thing any more. Its handle is
gone, and a wait for I/O ends only with its operation. The system may give the number to something
new before the closing returns. So the system is asked once, whatever it answers: after an error or
an interruption the number may already be that of another file.""")+"\n"+w("""In a fiber it is an `Op`, which belongs to the driver or to a helper thread until it is finished.
It ends the thing that it was made for, and its result is known by its `OpId`, not by the number.
If no helper thread can be started, the scheduler's own thread closes the thing. All this holds of
a number of a driver's own too (`rt.io`), which that driver may use again as soon as it has begun
to close the thing. If it hands the closing back, nobody else can do it: the `drop` returns, and the
thing is open until the driver ends.""")+"\n"+s[b:]
a="""closing it does nothing. std keeps which driver it is beside the number, and no two drivers of a
program count as one.
"""
assert s.count(a)==1
s=s.replace(a,a+"\n"+w("""Numbers are used again (`std.io.close`), and a driver is told only of what its own fibers close.
So it knows a result by its `OpId`. What it keeps under a number from one operation to the next, such as
a registration for events, counts for the next one only if it is sure that the thing was not
closed in between."""))
open(p,'w').write(s)
sub('/tmp/gen/rfc/0151.md',[
("returns when it is closed. A driver is never asked to cancel that.","returns when that is done. A driver is never asked to cancel it. The system is asked only once, even if it reports an error: Linux may give the number of the file to a new one before `close` returns, and a second try would close that one."),
("Each descriptor must be closed once, and its number not used for anything new before that.","Each file must be closed once. In a third case the closing of A frees its number, B is opened and gets it, and only then A's closing reports an error. B must stay usable. The same is tried with a driver's own numbers, and with a file that a thread closes while the driver still has its number registered for events."),
])
sub('/home/user/proverb/issues/runtimes-io-and-simulation.md',[
("22. Closing a file or a connection doesn't report a request to stop, and gives no error.","22. Closing a file or a connection doesn't report a request to stop, gives no error and is never tried a second time, since its number may be in use again before it returns.\n23. If a driver doesn't close something of its own, that stays open until the driver ends."),
])
