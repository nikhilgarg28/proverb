"""LLDB checks for a native assembler fixture and a compiler-generated program."""
import lldb


def check_frames(debugger, command, result, internal_dict):
    target = debugger.GetSelectedTarget()
    image = target.GetModuleAtIndex(0)
    code = image.FindSection("__TEXT").FindSubSection("__text")
    # Stop after _value reserves its 32-byte leaf frame. Its caller has saved FP/LR.
    stop_offset = 28
    caller_offset = 16
    breakpoint = target.BreakpointCreateBySBAddress(
        target.ResolveFileAddress(code.GetFileAddress() + stop_offset)
    )
    if not code.IsValid() or breakpoint.GetNumLocations() != 1:
        result.SetError("could not resolve the fixture breakpoint")
        return
    error = lldb.SBError()
    process = target.Launch(target.GetLaunchInfo(), error)
    if error.Fail():
        result.SetError(str(error))
        return
    try:
        thread = process.GetSelectedThread()
        if thread.GetStopReason() != lldb.eStopReasonBreakpoint:
            result.SetError("fixture failed to stop at its leaf")
            return
        frames = [thread.GetFrameAtIndex(i) for i in range(3)]
        pcs = [frame.GetPCAddress().GetFileAddress() for frame in frames[:2]]
        base = code.GetFileAddress()
        if pcs != [base + stop_offset, base + caller_offset]:
            result.SetError(f"unexpected leaf/caller PCs {pcs}, text at {base}")
        elif not frames[2].IsValid() or frames[2].GetModule() == image:
            result.SetError("failed to unwind the frame-pointer caller into system startup")
        else:
            result.AppendMessage("recovered the leaf, its caller and the platform startup frame")
    finally:
        process.Kill()


def check_compiler_frames(debugger, command, result, internal_dict):
    target = debugger.GetSelectedTarget()
    leaf, caller = ["pv_dev_" + name.encode().hex() for name in command.split()]
    breakpoint = target.BreakpointCreateByName(leaf)
    if breakpoint.GetNumLocations() != 1:
        result.SetError(f"could not resolve the named Proverb leaf {leaf}")
        return
    error = lldb.SBError()
    process = target.Launch(target.GetLaunchInfo(), error)
    if error.Fail():
        result.SetError(str(error))
        return
    try:
        thread = process.GetSelectedThread()
        if thread.GetStopReason() != lldb.eStopReasonBreakpoint:
            result.SetError("program failed to stop in its Proverb leaf")
            return
        frames = [thread.GetFrameAtIndex(i) for i in range(3)]
        names = [(frame.GetFunctionName() or "").lstrip("_") for frame in frames]
        if names != [leaf, caller, "main"]:
            result.SetError(f"unexpected Proverb stack {names}")
        else:
            result.AppendMessage("recovered the Proverb leaf, caller and C entry")
    finally:
        process.Kill()


def __lldb_init_module(debugger, internal_dict):
    debugger.HandleCommand("command script add -f macho_backtrace.check_frames check_proverb_frames")
    debugger.HandleCommand("command script add -f macho_backtrace.check_compiler_frames check_compiler_frames")
