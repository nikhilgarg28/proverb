// Exercise the Windows unwinder on the generated two-frame fixture. Mapping
// as an image resource gives RVAs their loaded layout without running entry.
#include <windows.h>
#include <stdint.h>
#include <stdio.h>

int wmain(int argc, wchar_t **argv) {
    if (argc != 2) return 1;
    HMODULE module = LoadLibraryExW(argv[1], NULL, LOAD_LIBRARY_AS_IMAGE_RESOURCE);
    if (!module) return 2;
    DWORD64 base = (DWORD64)(uintptr_t)module & ~3ULL;
    IMAGE_DOS_HEADER *dos = (IMAGE_DOS_HEADER *)(uintptr_t)base;
    IMAGE_NT_HEADERS64 *nt = (IMAGE_NT_HEADERS64 *)(uintptr_t)(base + dos->e_lfanew);
    IMAGE_DATA_DIRECTORY dir = nt->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_EXCEPTION];
    if (dir.Size != 2 * sizeof(RUNTIME_FUNCTION)) return 3;
    RUNTIME_FUNCTION *rows = (RUNTIME_FUNCTION *)(uintptr_t)(base + dir.VirtualAddress);
    const unsigned slots[] = {5, 17};  // sub rsp, 40 and sub rsp, 136
    for (unsigned i = 0; i < 2; ++i) {
        DWORD64 stack[32] = {0};
        stack[slots[i]] = base + nt->OptionalHeader.AddressOfEntryPoint;
        CONTEXT registers = {0};
        registers.Rip = base + rows[i].BeginAddress + (i == 0 ? 4 : 7);
        registers.Rsp = (DWORD64)(uintptr_t)stack;
        PVOID handler = NULL;
        DWORD64 frame = 0;
        RtlVirtualUnwind(UNW_FLAG_NHANDLER, base, registers.Rip, &rows[i],
                         &registers, &handler, &frame, NULL);
        if (registers.Rip != stack[slots[i]] ||
            registers.Rsp != (DWORD64)(uintptr_t)&stack[slots[i] + 1]) {
            fprintf(stderr, "unexpected virtual unwind of frame %u\n", i);
            return 4;
        }
    }
    FreeLibrary(module);
    return 0;
}
