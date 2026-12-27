#![forbid(unsafe_code)]
//! Standalone certificate verifier.
//!
//! Without `--expect-digest`, a successful run proves the stated claim for the
//! problem embedded in the certificate, whatever that problem is. Pass the
//! SHA-256 problem digest you expect (64 hex digits) to also require that the
//! certificate is about that exact problem.
use janus_cert::{verify, Limits, Verdict};
use std::{ffi::OsString, fs::File, io::BufReader, process::ExitCode};

const USAGE: &str = "usage: janus-verify CERTIFICATE [--expect-digest HEX]";

fn hex(bytes: &[u8]) -> String {
    bytes
        .iter()
        .fold(String::with_capacity(bytes.len() * 2), |mut s, b| {
            use std::fmt::Write;
            write!(&mut s, "{b:02x}").expect("String write");
            s
        })
}

fn parse_digest(text: &str) -> Option<[u8; 32]> {
    let text = text.as_bytes();
    if text.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, pair) in text.chunks(2).enumerate() {
        let digit = |c: u8| (c as char).to_digit(16);
        out[i] = (digit(pair[0])? * 16 + digit(pair[1])?) as u8;
    }
    Some(out)
}

/// Returns the certificate path and the optional expected digest.
fn parse_args(args: &[OsString]) -> Option<(&OsString, Option<[u8; 32]>)> {
    match args {
        [path] => Some((path, None)),
        [path, flag, digest] | [flag, digest, path] if flag == "--expect-digest" => {
            Some((path, Some(parse_digest(digest.to_str()?)?)))
        }
        _ => None,
    }
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args.iter().any(|a| a == "--help" || a == "-h") {
        println!("{USAGE}\n\nWithout --expect-digest, success only means the claim holds for the problem\nembedded in the certificate. Exit codes: 0 verified, 1 rejected, 2 usage or\nunreadable file, 3 resource limit.");
        return ExitCode::SUCCESS;
    }
    let Some((path, expected)) = parse_args(&args) else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let file = match File::open(path) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    match verify(BufReader::new(file), Limits::default(), None) {
        Verdict::Verified(v) => {
            let digest = hex(&v.problem_digest);
            if let Some(expected) = expected {
                if expected != v.problem_digest {
                    eprintln!(
                        "rejected: problem digest mismatch (certificate {digest}, expected {})",
                        hex(&expected)
                    );
                    return ExitCode::from(1);
                }
            }
            println!(
                "verified {:?} cardinality={} records={} reference_steps={}",
                v.claim, v.cardinality, v.records, v.guest_steps
            );
            println!("problem_digest={digest}");
            ExitCode::SUCCESS
        }
        Verdict::Unknown => {
            println!("unknown: verification resource limit");
            ExitCode::from(3)
        }
        Verdict::Rejected(e) => {
            eprintln!("rejected: {e:?}");
            ExitCode::from(1)
        }
    }
}
