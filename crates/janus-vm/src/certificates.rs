//! Producers only. The standalone checker never depends on this module.
use crate::{inverse as inv, search};
use janus_cert as cert;
use janus_ref::{encode_tape, State};
use std::io::{self, Write};

fn invalid() -> io::Error {
    io::Error::other("invalid search report or unsupported certificate input")
}
fn choices(v: &[usize]) -> io::Result<Vec<u32>> {
    v.iter()
        .map(|&x| u32::try_from(x).map_err(|_| invalid()))
        .collect()
}
fn edits(schedule: crate::reuse::Schedule) -> Vec<cert::Edit> {
    schedule
        .into_iter()
        .map(|(step, assignments)| cert::Edit { step, assignments })
        .collect()
}
fn cmp(c: inv::Cmp) -> cert::Cmp {
    match c {
        inv::Cmp::Eq => cert::Cmp::Eq,
        inv::Cmp::Ne => cert::Cmp::Ne,
        inv::Cmp::Lt => cert::Cmp::Lt,
        inv::Cmp::Le => cert::Cmp::Le,
        inv::Cmp::Gt => cert::Cmp::Gt,
        inv::Cmp::Ge => cert::Cmp::Ge,
    }
}
fn expr(e: inv::Expr) -> cert::Expr {
    use inv::Expr as E;
    match e {
        E::Bool(v) => cert::Expr::Bool(v),
        E::Cell {
            location,
            cmp: c,
            value,
        } => cert::Expr::Cell {
            location,
            cmp: cmp(c),
            value,
        },
        E::Output { index, item } => cert::Expr::Output { index, item },
        E::Status(s) => cert::Expr::Status(s),
        E::Step(c, v) => cert::Expr::Step(cmp(c), v),
        E::Fuel(c, v) => cert::Expr::Fuel(cmp(c), v),
        E::Pc(c, v) => cert::Expr::Pc(cmp(c), v),
        E::OutputLen(c, v) => cert::Expr::OutputLen(cmp(c), v),
        E::Not => cert::Expr::Not,
        E::And => cert::Expr::And,
        E::Or => cert::Expr::Or,
    }
}
fn predicate(p: &search::Predicate, out: &mut Vec<cert::Expr>) {
    use search::Predicate as P;
    match p {
        P::True => out.push(cert::Expr::Bool(true)),
        P::Cell { location, value } => out.push(cert::Expr::Cell {
            location: *location,
            cmp: cert::Cmp::Eq,
            value: value.clone(),
        }),
        P::Output { index, item } => out.push(cert::Expr::Output {
            index: *index,
            item: item.clone(),
        }),
        P::OutputLen(v) => out.push(cert::Expr::OutputLen(cert::Cmp::Eq, *v)),
        P::Status(s) => out.push(cert::Expr::Status(*s)),
        P::Not(p) => {
            predicate(p, out);
            out.push(cert::Expr::Not);
        }
        P::All(v) | P::Any(v) => {
            let all = matches!(p, P::All(_));
            if v.is_empty() {
                out.push(cert::Expr::Bool(all));
            } else {
                predicate(&v[0], out);
                for x in &v[1..] {
                    predicate(x, out);
                    out.push(if all { cert::Expr::And } else { cert::Expr::Or });
                }
            }
        }
    }
}
pub fn inverse_binding(
    p: &inv::Problem,
    initial: &State,
    prefix: Vec<cert::Prefix>,
) -> cert::Binding {
    cert::Binding {
        program: p.program().canonical_bytes(),
        tape: encode_tape(p.tape()),
        initial: initial.canonical_bytes(),
        anchor: p.root().canonical_bytes(),
        manifest: cert::Manifest {
            prefix,
            allowed: p.manifest().allowed_status.clone(),
            goal: p.manifest().goal.iter().cloned().map(expr).collect(),
            domains: p
                .manifest()
                .domains
                .iter()
                .map(|d| cert::Domain {
                    step: d.step,
                    target: d.target,
                    choices: d
                        .choices
                        .iter()
                        .cloned()
                        .map(|c| match c {
                            inv::Choice::NoChange => cert::Choice::NoChange,
                            inv::Choice::Set { value, cost } => cert::Choice::Set { value, cost },
                        })
                        .collect(),
                })
                .collect(),
        },
    }
}
pub fn search_binding(
    p: &search::Problem,
    initial: &State,
    prefix: Vec<cert::Prefix>,
) -> cert::Binding {
    let mut goal = Vec::new();
    predicate(&p.manifest().goal.predicate, &mut goal);
    cert::Binding {
        program: p.machine().program().canonical_bytes(),
        tape: encode_tape(p.machine().tape()),
        initial: initial.canonical_bytes(),
        anchor: p.root().canonical_bytes(),
        manifest: cert::Manifest {
            prefix,
            allowed: p.manifest().goal.allowed.clone(),
            goal,
            domains: p
                .manifest()
                .domains
                .iter()
                .map(|d| cert::Domain {
                    step: d.step,
                    target: d.target,
                    choices: d
                        .choices
                        .iter()
                        .cloned()
                        .map(|c| match c {
                            search::Choice::NoChange => cert::Choice::NoChange,
                            search::Choice::Set { value, cost } => {
                                cert::Choice::Set { value, cost }
                            }
                        })
                        .collect(),
                })
                .collect(),
        },
    }
}
fn key(k: inv::Key) -> cert::Key {
    cert::Key {
        cost: k.cost,
        rank: k.rank,
    }
}
fn inv_leaf(o: &inv::Outcome) -> cert::Outcome {
    match o {
        inv::Outcome::Goal { digest } => cert::Outcome::Goal(*digest),
        inv::Outcome::Rejected { digest, status } => cert::Outcome::Rejected {
            digest: *digest,
            status: *status,
        },
        inv::Outcome::Unreachable { step } => cert::Outcome::Unreachable(*step),
        inv::Outcome::Unknown(_) => cert::Outcome::Unknown,
    }
}
/// Decompose a canonical enumeration's unfinished suffix into maximal prefix subtrees.
fn tail(b: &cert::Binding, mut rank: u128, records: &mut Vec<cert::Record>) -> io::Result<()> {
    let d = &b.manifest.domains;
    let mut suffix = vec![1u128; d.len() + 1];
    for i in (0..d.len()).rev() {
        suffix[i] = suffix[i + 1]
            .checked_mul(d[i].choices.len() as u128)
            .ok_or_else(invalid)?;
    }
    while rank < suffix[0] {
        let depth = (0..=d.len())
            .find(|&i| rank.is_multiple_of(suffix[i]))
            .ok_or_else(invalid)?;
        let mut prefix = Vec::new();
        let mut cost = 0u128;
        for i in 0..depth {
            let j = ((rank / suffix[i + 1]) % (d[i].choices.len() as u128)) as usize;
            prefix.push(u32::try_from(j).map_err(|_| invalid())?);
            if let cert::Choice::Set { cost: c, .. } = d[i].choices[j] {
                cost = cost.checked_add(c).ok_or_else(invalid)?;
            }
        }
        records.push(cert::Record {
            prefix,
            bound: cert::Key { cost, rank },
            leaf: cert::Leaf::Open,
        });
        rank = rank.checked_add(suffix[depth]).ok_or_else(invalid)?;
    }
    Ok(())
}
fn emit<W: Write>(
    out: W,
    b: &cert::Binding,
    h: cert::Header,
    mut records: Vec<cert::Record>,
) -> io::Result<W> {
    records.sort_by_key(|r| r.bound.rank);
    let mut w = cert::Writer::new(out, b, &h)?;
    for mut r in records {
        // A complete result may have safely dominated pending prefixes. Convert only independently
        // checkable bounds; the verifier still recomputes them and rejects false producer claims.
        if r.leaf == cert::Leaf::Open && h.claim == cert::Claim::Optimal {
            if h.witness.as_ref().is_some_and(|x| r.bound > x.key) {
                r.leaf = cert::Leaf::CostPruned;
            } else {
                return Err(invalid());
            }
        }
        w.record(&r)?;
    }
    w.finish()
}
pub fn write_inverse<W: Write>(
    out: W,
    p: &inv::Problem,
    b: &cert::Binding,
    r: &inv::Report,
    witness_only: bool,
) -> io::Result<W> {
    let claim = if witness_only {
        cert::Claim::Witness
    } else {
        match r.verdict {
            inv::Verdict::Optimal => cert::Claim::Optimal,
            inv::Verdict::Infeasible => cert::Claim::Infeasible,
            _ => cert::Claim::Partial,
        }
    };
    let witness = if let Some(w) = &r.witness {
        Some(cert::Witness {
            choices: choices(&w.choices)?,
            key: key(w.key),
            edits: edits(p.schedule(&w.choices).map_err(|_| invalid())?),
            outcome_digest: w.digest,
        })
    } else {
        None
    };
    if witness_only && witness.is_none() {
        return Err(invalid());
    }
    let mut records = Vec::new();
    if !witness_only {
        for x in &r.ledger {
            records.push(cert::Record {
                prefix: choices(&x.prefix)?,
                bound: key(x.bound),
                leaf: match &x.kind {
                    inv::RecordKind::BoundPruned => cert::Leaf::CostPruned,
                    inv::RecordKind::Evaluated(o) => cert::Leaf::Evaluated(inv_leaf(o)),
                },
            });
        }
        for x in &r.pending {
            records.push(cert::Record {
                prefix: choices(&x.prefix)?,
                bound: key(x.bound),
                leaf: cert::Leaf::Open,
            });
        }
        if let Some(rank) = r.remaining_from_rank {
            tail(b, rank, &mut records)?;
        }
    }
    emit(out, b, cert::Header { claim, witness }, records)
}
/// The second search API omits rejection digests, so producer replays resolved leaves to fill
/// wire evidence. The checker independently repeats every required replay.
pub fn write_search<W: Write>(
    out: W,
    p: &search::Problem,
    b: &cert::Binding,
    r: &search::Report,
    witness_only: bool,
) -> io::Result<W> {
    let claim = if witness_only {
        cert::Claim::Witness
    } else {
        match r.verdict {
            search::Verdict::Optimal => cert::Claim::Optimal,
            search::Verdict::Infeasible => cert::Claim::Infeasible,
            _ => cert::Claim::Partial,
        }
    };
    let witness = if let Some(w) = &r.witness {
        Some(cert::Witness {
            choices: choices(&w.choices)?,
            key: cert::Key {
                cost: w.cost,
                rank: w.rank,
            },
            edits: edits(p.candidate(&w.choices).map_err(|_| invalid())?.2),
            outcome_digest: w.end.digest(),
        })
    } else {
        None
    };
    if witness_only && witness.is_none() {
        return Err(invalid());
    }
    let mut records = Vec::new();
    if !witness_only {
        for x in &r.ledger {
            match x {
                search::Ledger::Leaf {
                    rank,
                    cost,
                    outcome,
                } => {
                    let c = p.choices_at(*rank).map_err(|_| invalid())?;
                    let actual = if *outcome == search::Outcome::Unresolved {
                        cert::Outcome::Unknown
                    } else {
                        let e = search::reference_replay(p, &c, p.root().fuel)
                            .map_err(|_| invalid())?;
                        if e.outcome != *outcome {
                            return Err(invalid());
                        }
                        match e.outcome {
                            search::Outcome::Success => cert::Outcome::Goal(e.end.digest()),
                            search::Outcome::GoalFalse => cert::Outcome::Rejected {
                                digest: e.end.digest(),
                                status: e.end.status,
                            },
                            search::Outcome::Unreachable(step) => cert::Outcome::Unreachable(step),
                            search::Outcome::Unresolved => cert::Outcome::Unknown,
                        }
                    };
                    records.push(cert::Record {
                        prefix: choices(&c)?,
                        bound: cert::Key {
                            cost: *cost,
                            rank: *rank,
                        },
                        leaf: cert::Leaf::Evaluated(actual),
                    });
                }
                search::Ledger::Pruned {
                    prefix,
                    first_rank,
                    lower_bound,
                    ..
                } => records.push(cert::Record {
                    prefix: choices(prefix)?,
                    bound: cert::Key {
                        cost: *lower_bound,
                        rank: *first_rank,
                    },
                    leaf: cert::Leaf::CostPruned,
                }),
            }
        }
        for x in &r.pending {
            records.push(cert::Record {
                prefix: choices(&x.prefix)?,
                bound: cert::Key {
                    cost: x.lower_bound,
                    rank: x.first_rank,
                },
                leaf: cert::Leaf::Open,
            });
        }
        if let Some((rank, _)) = r.unexplored_tail {
            tail(b, rank, &mut records)?;
        }
    }
    emit(out, b, cert::Header { claim, witness }, records)
}
