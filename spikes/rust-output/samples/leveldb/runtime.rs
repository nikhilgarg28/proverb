pub(crate) use std::process::abort;
pub(crate) fn or_abort<T, E>(result: Result<T, E>) -> T {
    match result {
        Ok(v) => v,
        Err(_) => abort(),
    }
}
