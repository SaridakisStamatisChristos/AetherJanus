#![forbid(unsafe_code)]
use janus_ir::{VerifiedProgram, MAX_JSON};
use janus_ref::Machine;
use std::{collections::BTreeMap, io::Read};
fn main() {
    match run() {
        Ok(()) => {}
        Err((code, e)) => {
            eprintln!("{e}");
            std::process::exit(code);
        }
    }
}
fn run() -> Result<(), (i32, String)> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if !(args.len() == 2 && args[0] == "validate" || args.len() == 3 && args[0] == "run") {
        return Err((2, "usage: janus validate FILE | janus run FILE FUEL".into()));
    }
    let f = std::fs::File::open(&args[1]).map_err(|e| (3, e.to_string()))?;
    let mut bytes = Vec::new();
    f.take(MAX_JSON as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| (3, e.to_string()))?;
    let p = VerifiedProgram::parse(&bytes).map_err(|e| (2, e))?;
    if args[0] == "validate" {
        println!("{}", p.digest_hex());
        return Ok(());
    }
    let fuel = args[2].parse::<u64>().map_err(|e| (2, e.to_string()))?;
    let m = Machine::new(p, vec![]).map_err(|e| (3, format!("{e:?}")))?;
    let s = m
        .initial(None, BTreeMap::new(), fuel)
        .map_err(|e| (3, format!("{e:?}")))?;
    let t = m.run(s).map_err(|e| (3, format!("{e:?}")))?;
    println!(
        "{}",
        serde_json::to_string(t.states.last().ok_or((3, "empty trace".into()))?)
            .map_err(|e| (3, e.to_string()))?
    );
    Ok(())
}
