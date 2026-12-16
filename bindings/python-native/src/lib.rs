#![forbid(unsafe_code)]
use pyo3::prelude::*;

/// Runs the same native command implementation as the CLI. The GIL is released
/// for all execution, archive replay, and verification work.
#[pyfunction]
fn invoke(py: Python<'_>, args: Vec<String>) -> (i32, String, String) {
    py.allow_threads(move || {
        let mut out = Vec::new();
        let result = janus_cli::execute(&args, &mut out);
        let stdout = String::from_utf8_lossy(&out).into_owned();
        match result {
            Ok(()) => (0, stdout, String::new()),
            Err((code, message)) => (
                code,
                stdout,
                serde_json::json!({"code":code,"error":message}).to_string(),
            ),
        }
    })
}

#[pymodule]
fn _aetherjanus_native(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(invoke, m)?)?;
    Ok(())
}
