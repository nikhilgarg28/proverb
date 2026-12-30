# reap.py: python3 reap.py cargo nextest run ...
import ctypes, os, subprocess, sys, time
if ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) != 0:  # PR_SET_CHILD_SUBREAPER
    raise OSError(ctypes.get_errno(), 'could not register as a child subreaper')
child = subprocess.Popen(sys.argv[1:]).pid
while True:
    pid, status = os.wait()
    if pid == child:
        break
end = time.time() + 5
while time.time() < end:
    try:
        if os.waitpid(-1, os.WNOHANG)[0] == 0:
            time.sleep(0.1)
    except ChildProcessError:
        break
sys.exit(os.waitstatus_to_exitcode(status))
