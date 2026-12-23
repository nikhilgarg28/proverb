fn paths(rows: u32, columns: u32) -> u32 {
    if rows == 0 || columns == 0 {
        return 1;
    }

    paths(rows - 1, columns) + paths(rows, columns - 1)
}
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n > 200 { u32::MAX } else { paths(3, n) }
}
