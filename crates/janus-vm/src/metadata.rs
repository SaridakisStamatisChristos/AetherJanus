use crate::fixed_width::ArithmeticFault;
use janus_ref::{Error, Fault, Status};

pub(crate) fn fixed_fault(e: ArithmeticFault) -> Fault {
    match e {
        ArithmeticFault::DivideByZero => Fault::DivideByZero,
        ArithmeticFault::Overflow => Fault::Overflow,
    }
}

pub(crate) fn select_pc(pc: u32, proposed: u32, intrinsic: Status) -> u32 {
    match intrinsic {
        Status::Running => proposed,
        _ => pc,
    }
}

pub(crate) fn advance(
    step: u64,
    fuel: u64,
    intrinsic: Status,
) -> Result<(u64, u64, Status), Error> {
    if fuel == 0 {
        return Err(Error::Invariant);
    }
    let fuel = fuel - 1;
    let step = match step.checked_add(1) {
        Some(step) => step,
        None => return Err(Error::Limit),
    };
    let status = match intrinsic {
        Status::Running if fuel == 0 => Status::FuelExhausted,
        status => status,
    };
    Ok((step, fuel, status))
}
