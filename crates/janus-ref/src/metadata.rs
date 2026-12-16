use crate::fixed_width::ArithmeticFault;
use crate::{Error, Fault, Status};

pub(crate) fn fixed_fault(e: ArithmeticFault) -> Fault {
    match e {
        ArithmeticFault::DivideByZero => Fault::DivideByZero,
        ArithmeticFault::Overflow => Fault::Overflow,
    }
}

pub(crate) fn finish(
    pc: u32,
    next_pc: u32,
    step: u64,
    fuel: u64,
    intrinsic: Status,
) -> Result<(u32, u64, u64, Status), Error> {
    if fuel == 0 {
        return Err(Error::Invariant);
    }
    let step = match step.checked_add(1) {
        Some(step) => step,
        None => return Err(Error::Limit),
    };
    let fuel = fuel - 1;
    match intrinsic {
        Status::Running => {
            let status = if fuel == 0 {
                Status::FuelExhausted
            } else {
                Status::Running
            };
            Ok((next_pc, step, fuel, status))
        }
        status => Ok((pc, step, fuel, status)),
    }
}
