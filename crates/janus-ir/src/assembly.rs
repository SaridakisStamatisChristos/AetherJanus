//! Assembly is a front end only; its output passes the ordinary IR verifier.
use super::{
    exact, Channel, Heap, Instr, Program, Ty, Value, VerifiedProgram, EXACT_LIMITS, EXACT_VERSION,
    MAX_CHANNELS, MAX_INSTRUCTIONS, MAX_JSON, MAX_REGISTERS, VERSION,
};
use std::collections::BTreeMap;

fn ty(s: &str) -> Result<Ty, String> {
    match s {
        "bool" => Ok(Ty::Bool),
        "i64" => Ok(Ty::I64),
        "u64" => Ok(Ty::U64),
        "bigint" => Ok(Ty::Bigint),
        "rational" => Ok(Ty::Rational),
        _ => Err(format!("unknown type {s}")),
    }
}
fn value(t: Ty, s: &str) -> Result<Value, String> {
    match t {
        Ty::Bool => match s {
            "true" => Ok(Value::Bool(true)),
            "false" => Ok(Value::Bool(false)),
            _ => Err("invalid bool".into()),
        },
        Ty::I64 => {
            let v = s.parse::<i64>().map_err(|_| "invalid i64")?;
            if v.to_string() != s {
                return Err("noncanonical i64".into());
            }
            Ok(Value::I64(v))
        }
        Ty::U64 => {
            let v = s.parse::<u64>().map_err(|_| "invalid u64")?;
            if v.to_string() != s {
                return Err("noncanonical u64".into());
            }
            Ok(Value::U64(v))
        }
        Ty::Bigint => exact::Int::parse(s, EXACT_LIMITS)
            .map(Value::Bigint)
            .map_err(|e| format!("invalid bigint: {e:?}")),
        Ty::Rational => {
            let (n, d) = s
                .split_once('/')
                .ok_or("expected canonical numerator/denominator")?;
            exact::Rational::parse(n, d, EXACT_LIMITS)
                .map(Value::Rational)
                .map_err(|e| format!("invalid rational: {e:?}"))
        }
    }
}
fn identifier(s: &str) -> bool {
    let mut c = s.bytes();
    matches!(c.next(), Some(b'a'..=b'z' | b'A'..=b'Z' | b'_'))
        && c.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && s.len() <= 256
}
fn named(map: &BTreeMap<String, u32>, s: &str) -> Result<u32, String> {
    map.get(s)
        .copied()
        .ok_or_else(|| format!("unknown name {s}"))
}
pub fn compile(source: &str) -> Result<VerifiedProgram, String> {
    if source.len() > MAX_JSON {
        return Err("assembly input limit".into());
    }
    let mut registers = Vec::new();
    let mut channels = Vec::new();
    let mut heap = None;
    let mut regs = BTreeMap::new();
    let mut chans = BTreeMap::new();
    let mut labels = BTreeMap::new();
    let mut rows = Vec::new();
    let mut code = false;
    for (line, raw) in source.lines().enumerate() {
        let line = line + 1;
        let s = raw.split('#').next().unwrap_or("").trim();
        if s.is_empty() {
            continue;
        }
        let result = (|| -> Result<(), String> {
            if s.starts_with('.') {
                if code {
                    return Err("declaration after code".into());
                }
                let f: Vec<_> = s.split_whitespace().collect();
                match f.as_slice() {
                    [".reg", name, t] => {
                        if !identifier(name)
                            || regs.contains_key(*name)
                            || registers.len() >= MAX_REGISTERS
                        {
                            return Err("invalid/duplicate register or limit".into());
                        }
                        regs.insert((*name).to_string(), registers.len() as u32);
                        registers.push(ty(t)?);
                    }
                    [".channel", name, t] => {
                        if !identifier(name)
                            || chans.contains_key(*name)
                            || channels.len() >= MAX_CHANNELS
                        {
                            return Err("invalid/duplicate channel or limit".into());
                        }
                        chans.insert((*name).to_string(), channels.len() as u32);
                        channels.push(Channel {
                            name: (*name).to_string(),
                            ty: ty(t)?,
                        });
                    }
                    [".heap", t, cap, d] => {
                        if heap.is_some() {
                            return Err("duplicate heap".into());
                        }
                        let t = ty(t)?;
                        let capacity = cap.parse::<u32>().map_err(|_| "invalid capacity")?;
                        if capacity.to_string() != *cap {
                            return Err("noncanonical capacity".into());
                        }
                        heap = Some(Heap {
                            ty: t,
                            capacity,
                            default: value(t, d)?,
                        });
                    }
                    _ => return Err("invalid directive".into()),
                }
            } else {
                code = true;
                if let Some(name) = s.strip_suffix(':') {
                    if !identifier(name)
                        || labels.contains_key(name)
                        || labels.len() >= MAX_INSTRUCTIONS
                    {
                        return Err("invalid/duplicate label or limit".into());
                    }
                    labels.insert(name.to_string(), rows.len() as u32);
                } else {
                    if rows.len() >= MAX_INSTRUCTIONS {
                        return Err("instruction limit".into());
                    }
                    rows.push((line, s));
                }
            }
            Ok(())
        })();
        result.map_err(|e| format!("line {line}: {e}"))?;
    }
    let heap = heap.ok_or("missing .heap")?;
    if labels.values().any(|x| *x as usize >= rows.len()) {
        return Err("label outside code".into());
    }
    let mut instructions = Vec::new();
    for (line, s) in rows {
        let at = s.find(char::is_whitespace).unwrap_or(s.len());
        let op = s[..at].to_ascii_uppercase();
        let tail = s[at..].trim();
        let args: Vec<_> = if tail.is_empty() {
            vec![]
        } else {
            tail.split(',').map(str::trim).collect()
        };
        let result = (|| -> Result<Instr, String> {
            let r = |s| named(&regs, s);
            let c = |s| named(&chans, s);
            let l = |s| named(&labels, s);
            use Instr::*;
            let i = match (op.as_str(), args.as_slice()) {
                ("NOP", []) => Nop {},
                ("HALT", []) => Halt {},
                ("CONST", [d, v]) => {
                    let dst = r(d)?;
                    Const {
                        dst,
                        value: value(registers[dst as usize], v)?,
                    }
                }
                ("MOV", [d, s]) => Mov {
                    dst: r(d)?,
                    src: r(s)?,
                },
                ("NEG", [d, s]) => Neg {
                    dst: r(d)?,
                    src: r(s)?,
                },
                ("NOT", [d, s]) => Not {
                    dst: r(d)?,
                    src: r(s)?,
                },
                ("ADD", [d, a, b]) => Add {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("SUB", [d, a, b]) => Sub {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("MUL", [d, a, b]) => Mul {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("DIV", [d, a, b]) => Div {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("REM", [d, a, b]) => Rem {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("AND", [d, a, b]) => And {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("OR", [d, a, b]) => Or {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("XOR", [d, a, b]) => Xor {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("SHL", [d, a, b]) => Shl {
                    dst: r(d)?,
                    value: r(a)?,
                    count: r(b)?,
                },
                ("SHR", [d, a, b]) => Shr {
                    dst: r(d)?,
                    value: r(a)?,
                    count: r(b)?,
                },
                ("EQ", [d, a, b]) => Eq {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("NE", [d, a, b]) => Ne {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("LT", [d, a, b]) => Lt {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("LE", [d, a, b]) => Le {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("GT", [d, a, b]) => Gt {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("GE", [d, a, b]) => Ge {
                    dst: r(d)?,
                    lhs: r(a)?,
                    rhs: r(b)?,
                },
                ("SELECT", [d, a, b, e]) => Select {
                    dst: r(d)?,
                    cond: r(a)?,
                    yes: r(b)?,
                    no: r(e)?,
                },
                ("LOAD", [d, a]) => Load {
                    dst: r(d)?,
                    index: r(a)?,
                },
                ("STORE", [a, s]) => Store {
                    index: r(a)?,
                    src: r(s)?,
                },
                ("READ", [d, a]) => Read {
                    dst: r(d)?,
                    channel: c(a)?,
                },
                ("EMIT", [a, s]) => Emit {
                    channel: c(a)?,
                    src: r(s)?,
                },
                ("JMP", [t]) => Jmp { target: l(t)? },
                ("BR", [a, y, n]) => Br {
                    cond: r(a)?,
                    yes: l(y)?,
                    no: l(n)?,
                },
                ("ASSERT", [a]) => Assert { cond: r(a)? },
                _ => return Err(format!("invalid opcode or operands: {op}")),
            };
            Ok(i)
        })();
        instructions.push(result.map_err(|e| format!("line {line}: {e}"))?);
    }
    VerifiedProgram::verify(Program {
        format: if registers.iter().any(|t| t.is_exact())
            || heap.ty.is_exact()
            || channels.iter().any(|c| c.ty.is_exact())
        {
            EXACT_VERSION.into()
        } else {
            VERSION.into()
        },
        registers,
        heap,
        channels,
        instructions,
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn same_ir() {
        let a = compile(".reg a i64\n.heap i64 0 0\nhalt\n").unwrap();
        let b=VerifiedProgram::parse(br#"{"format":"janus-program-v1","registers":["i64"],"heap":{"type":"i64","capacity":0,"default":{"i64":"0"}},"channels":[],"instructions":[{"op":"HALT"}]}"#).unwrap();
        assert_eq!(a, b);
    }
    #[test]
    fn forward_and_backward_labels() {
        let p = compile(".reg a bool\n.heap i64 0 0\nloop:\nbr a, end, loop\nend:\nhalt").unwrap();
        assert_eq!(
            p.program().instructions[0],
            Instr::Br {
                cond: 0,
                yes: 1,
                no: 0
            }
        );
    }
    #[test]
    fn malformed() {
        for s in [
            ".heap i64 0 0\njmp no",
            ".heap i64 0 0\nhalt extra",
            ".heap i64 0 -0\nhalt",
            ".heap i64 0 0\nend:\nhalt\nend:",
            ".reg a bool\n.heap i64 0 0\nCONST a, 1\nHALT",
            ".heap i64 0 0\nHALT\nend:",
        ] {
            assert!(compile(s).is_err(), "{s}");
        }
    }
}
