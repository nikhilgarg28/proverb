#!/usr/bin/env python3
"""Run a Linux test command and reap orphaned compiler daemons after it exits."""
import ctypes
import os
import subprocess
import sys


def main(args):
    if not args:
        sys.exit("usage: reap.py COMMAND [ARG ...]")
    # PID 1 in this workspace does not collect exited double-forked children.
    libc = ctypes.CDLL(None, use_errno=True)
    PR_SET_CHILD_SUBREAPER = 36
    if libc.prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0):
        err = ctypes.get_errno()
        raise OSError(err, os.strerror(err))
    proc = subprocess.Popen(args)
    while True:
        try:
            pid, status = os.waitpid(-1, 0)
        except ChildProcessError:
            break
        if pid == proc.pid:
            proc.returncode = os.waitstatus_to_exitcode(status)
    if proc.returncode is None:
        sys.exit("lost test exit status")
    return proc.returncode if proc.returncode >= 0 else 128 - proc.returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
