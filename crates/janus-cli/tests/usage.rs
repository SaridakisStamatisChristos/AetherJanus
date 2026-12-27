use janus_cli::{execute, USAGE};

fn janus(args: &[&str]) -> Result<String, (i32, String)> {
    let args: Vec<_> = args.iter().map(|s| (*s).to_owned()).collect();
    let mut out = Vec::new();
    execute(&args, &mut out)?;
    Ok(String::from_utf8(out).unwrap())
}
#[test]
fn help_and_version() {
    for args in [
        &["--help"][..],
        &["-h"],
        &["help"],
        &["solve", "--help"],
        &["run", "x.json", "-h"],
    ] {
        assert_eq!(janus(args).as_deref(), Ok(USAGE));
    }
    let version = concat!("janus ", env!("CARGO_PKG_VERSION"), "\n");
    assert_eq!(janus(&["--version"]).as_deref(), Ok(version));
    for args in [&[][..], &["nonsense"]] {
        let (code, message) = janus(args).unwrap_err();
        assert_eq!(code, 2);
        assert!(message.contains("janus --help"), "{message}");
    }
}
/// Every command dispatched in the source is documented, so help cannot lag.
#[test]
fn help_lists_every_command() {
    let source = include_str!("../src/lib.rs");
    let body = &source[source.find("pub fn execute").unwrap()..];
    let mut commands = 0;
    for line in body.lines() {
        // Top-level match arms of `execute` are indented by eight spaces.
        let Some(arm) = line.strip_prefix("        \"") else {
            continue;
        };
        let Some((names, _)) = arm.split_once("\" =>") else {
            continue;
        };
        for name in names.split("\" | \"") {
            commands += 1;
            assert!(USAGE.contains(&format!("\n  {name} ")), "{name}");
        }
    }
    assert_eq!(commands, 18);
}
