#![forbid(unsafe_code)]
use janus_cert::{verify, Limits, Verdict};
use std::{fs::File, io::BufReader, process::ExitCode};

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().collect();
    if args.len() != 2 {
        eprintln!("usage: janus-verify CERTIFICATE");
        return ExitCode::from(2);
    }
    let file = match File::open(&args[1]) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::from(2);
        }
    };
    match verify(BufReader::new(file), Limits::default(), None) {
        Verdict::Verified(v) => {
            println!(
                "verified {:?} cardinality={} records={} reference_steps={}",
                v.claim, v.cardinality, v.records, v.guest_steps
            );
            let digest: String =
                v.problem_digest
                    .iter()
                    .fold(String::with_capacity(64), |mut s, b| {
                        use std::fmt::Write;
                        write!(&mut s, "{b:02x}").expect("String write");
                        s
                    });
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
