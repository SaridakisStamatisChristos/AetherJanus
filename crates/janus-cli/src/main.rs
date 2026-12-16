#![forbid(unsafe_code)]
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if let Err((code, message)) = janus_cli::execute(&args, &mut std::io::stdout().lock()) {
        eprintln!("{}", serde_json::json!({"code":code,"error":message}));
        std::process::exit(code);
    }
}
