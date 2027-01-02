//! Arithmetic while compiling, with the same results and messages as that of a compiled program (`FunctionWriter::binary` and `number`).

use crate::ast::BinaryOp;
use crate::checker::types::Prim;
use std::cmp::Ordering;

/// Why there is no result.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Wrong {
    /// What the program would say when it stops.
    Stops(&'static str),
    DoesNotFit(Prim),
}

/// Numbers are kept in 64 bits. Those without a sign have zeros in front.
pub fn wide(prim: Prim, value: i64) -> i128 {
    match prim {
        Prim::Int(64, false) => value as u64 as i128,
        _ => value as i128,
    }
}

pub fn fits(prim: Prim, value: i128) -> bool {
    narrow(prim, value).is_some()
}

fn narrow(prim: Prim, value: i128) -> Option<i64> {
    let is_inside = match prim {
        Prim::Char => u32::try_from(value).ok().and_then(char::from_u32).is_some(),
        Prim::Int(bits, true) => value >= -(1i128 << (bits - 1)) && value < 1i128 << (bits - 1),
        Prim::Int(bits, false) => value >= 0 && value < 1i128 << bits,
        _ => unreachable!("{:?} is no whole number", prim),
    };
    is_inside.then_some(value as i64)
}

pub const SHIFT_TOO_FAR: &str = "a number can only be shifted by fewer bits than it has";

const OVERFLOW: Wrong = Wrong::Stops("integer overflow");

pub fn compares(op: BinaryOp, order: Option<Ordering>) -> Option<bool> {
    Some(match op {
        BinaryOp::Eq => order == Some(Ordering::Equal),
        BinaryOp::NotEq => order != Some(Ordering::Equal),
        BinaryOp::Less => order == Some(Ordering::Less),
        BinaryOp::LessEq => matches!(order, Some(Ordering::Less | Ordering::Equal)),
        BinaryOp::Greater => order == Some(Ordering::Greater),
        BinaryOp::GreaterEq => matches!(order, Some(Ordering::Greater | Ordering::Equal)),
        _ => return None,
    })
}

/// Also for `bool` and `char`, which can only be compared. That gives 0 or 1.
pub fn binary(prim: Prim, a: i64, op: BinaryOp, b: i64) -> Result<i64, Wrong> {
    let (a, b) = (wide(prim, a), wide(prim, b));
    if let Some(found) = compares(op, Some(a.cmp(&b))) {
        return Ok(found as i64);
    }
    if let (BinaryOp::AddOverflows | BinaryOp::SubOverflows | BinaryOp::MulOverflows, Some(plain)) = (op, op.plain()) {
        return Ok(arithmetic(prim, a, plain, b).is_err() as i64);
    }
    arithmetic(prim, a, op, b).map(|value| value as i64)
}

/// No comparison.
pub fn arithmetic(prim: Prim, a: i128, op: BinaryOp, b: i128) -> Result<i128, Wrong> {
    let result = match op {
        BinaryOp::Add => Some(a + b),
        BinaryOp::Sub => Some(a - b),
        BinaryOp::Mul => a.checked_mul(b),
        BinaryOp::Div | BinaryOp::Rem => {
            if b == 0 {
                return Err(Wrong::Stops("division by zero"));
            }
            // The remainder would fit, but computers refuse both.
            let quotient = narrow(prim, a / b).map(i128::from);
            if op == BinaryOp::Div { quotient.map(|_| a / b) } else { quotient.map(|_| a % b) }
        }
        BinaryOp::BitAnd => Some(a & b),
        BinaryOp::BitOr => Some(a | b),
        BinaryOp::BitXor => Some(a ^ b),
        BinaryOp::ShiftLeft | BinaryOp::ShiftRight => {
            let Prim::Int(bits, signed) = prim else { return Err(Wrong::Stops("this is no arithmetic")) };
            if b < 0 || b >= bits as i128 {
                return Err(Wrong::Stops(SHIFT_TOO_FAR));
            }
            Some(match op {
                BinaryOp::ShiftRight => a >> b,
                // What does not fit any more is gone.
                _ => wrapped(bits, signed, a << b),
            })
        }
        BinaryOp::WrappingAdd | BinaryOp::WrappingSub | BinaryOp::WrappingMul => {
            let Prim::Int(bits, signed) = prim else { return Err(Wrong::Stops("this is no arithmetic")) };
            Some(wrapped(bits, signed, match op {
                BinaryOp::WrappingAdd => a + b,
                BinaryOp::WrappingSub => a - b,
                // Two of 64 bits can need all 128, but only the lower half matters.
                _ => a.wrapping_mul(b),
            }))
        }
        _ => return Err(Wrong::Stops("this is no arithmetic")),
    };
    result.filter(|value| fits(prim, *value)).ok_or(OVERFLOW)
}

/// Only the bits that there is a place for
fn wrapped(bits: u8, signed: bool, value: i128) -> i128 {
    let size = 1i128 << bits;
    let kept = value.rem_euclid(size);
    if signed && kept >= size / 2 { kept - size } else { kept }
}

pub fn negate(prim: Prim, value: i64) -> Result<i64, Wrong> {
    narrow(prim, -wide(prim, value)).ok_or(OVERFLOW)
}

/// Not a comparison. An `f32` is kept as the `f64` with the same value.
pub fn float(bits: u8, a: f64, op: BinaryOp, b: f64) -> f64 {
    macro_rules! compute {
        ($a:expr, $b:expr) => {
            match op {
                BinaryOp::Add => $a + $b,
                BinaryOp::Sub => $a - $b,
                BinaryOp::Mul => $a * $b,
                BinaryOp::Div => $a / $b,
                BinaryOp::Rem => $a % $b,
                _ => unreachable!("{:?} gives no number", op),
            }
        };
    }
    if bits == 32 { compute!(a as f32, b as f32) as f64 } else { compute!(a, b) }
}

/// From a whole number or a character.
pub fn convert(from: Prim, to: Prim, value: i64) -> Result<i64, Wrong> {
    narrow(to, wide(from, value)).ok_or(Wrong::DoesNotFit(to))
}

/// How far a number of this type is shifted
pub fn count(to: Prim, value: i64) -> Result<i64, Wrong> {
    narrow(to, value.into()).ok_or(Wrong::Stops(SHIFT_TOO_FAR))
}

pub fn to_float(from: Prim, bits: u8, value: i64) -> f64 {
    let value = wide(from, value);
    if bits == 32 { value as f32 as f64 } else { value as f64 }
}

pub fn from_float(to: Prim, value: f64) -> Result<i64, Wrong> {
    let whole = value.trunc();
    let limit = match to {
        Prim::Int(bits, signed) => 2f64.powi(bits as i32 - signed as i32),
        _ => 2f64.powi(32),
    };
    let lowest = if matches!(to, Prim::Int(_, true)) { -limit } else { 0.0 };
    // Nothing compares with not a number.
    if !(whole >= lowest && whole < limit) {
        return Err(Wrong::DoesNotFit(to));
    }
    Ok(whole as i128 as i64)
}

/// The fewest digits that read back as the same number, as `float_to_string` of the runtime writes them.
pub fn float_text(value: f64, is_single: bool) -> String {
    if value.is_nan() {
        return "nan".to_string();
    }
    if value.is_infinite() {
        return if value < 0.0 { "-inf" } else { "inf" }.to_string();
    }
    let shortest = if is_single { format!("{:e}", value as f32) } else { format!("{:e}", value) };
    let (digits, _) = shortest.split_once('e').expect("that was asked for");
    let decimals = digits.split_once('.').map_or(0, |(_, decimals)| decimals.len());
    let text = format!("{:.*e}", decimals, value);
    let (digits, exponent) = text.split_once('e').expect("that was asked for");
    let exponent: i32 = exponent.parse().expect("it is a number");
    if (-5..16).contains(&exponent) {
        let places = (decimals as i32 - exponent).max(1) as usize;
        return format!("{:.*}", places, value);
    }
    format!("{}e{}{:02}", digits, if exponent < 0 { '-' } else { '+' }, exponent.abs())
}

/// With this many digits after the point, as `end_fixedText` of the runtime writes it.
pub fn fixed_text(value: f64, digits: usize) -> String {
    if !value.is_finite() {
        return float_text(value, false);
    }
    let text = format!("{:.*}", digits, value);
    match text.strip_prefix('-') {
        Some(zero) if zero.bytes().all(|byte| b"0.".contains(&byte)) => zero.to_string(),
        _ => text,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const I32: Prim = Prim::Int(32, true);
    const U64: Prim = Prim::Int(64, false);

    #[test]
    fn whole_numbers_have_limits() {
        assert_eq!(binary(I32, i32::MAX as i64, BinaryOp::Add, 1), Err(OVERFLOW));
        assert_eq!(binary(U64, -1, BinaryOp::Greater, 1), Ok(1));
        assert_eq!(binary(U64, -1, BinaryOp::Mul, -1), Err(OVERFLOW));
        assert_eq!(binary(U64, -1, BinaryOp::Div, 1), Ok(-1));
        assert_eq!(binary(I32, i32::MIN as i64, BinaryOp::Rem, -1), Err(OVERFLOW));
        assert_eq!(binary(I32, -7, BinaryOp::Rem, 2), Ok(-1));
        assert_eq!(binary(I32, 1, BinaryOp::ShiftLeft, 31), Ok(i32::MIN as i64));
        assert_eq!(binary(U64, -1, BinaryOp::ShiftLeft, 63), Ok(i64::MIN));
        assert_eq!(binary(U64, -1, BinaryOp::ShiftRight, 63), Ok(1));
        assert_eq!(binary(I32, -5, BinaryOp::ShiftRight, 1), Ok(-3));
        assert_eq!(binary(Prim::Int(8, false), 0xf0, BinaryOp::ShiftLeft, 1), Ok(0xe0));
        assert_eq!(binary(I32, 1, BinaryOp::ShiftLeft, 32), Err(Wrong::Stops(SHIFT_TOO_FAR)));
        assert_eq!(binary(I32, 1, BinaryOp::ShiftRight, -1), Err(Wrong::Stops(SHIFT_TOO_FAR)));
        assert_eq!(negate(Prim::Int(8, true), -128), Err(OVERFLOW));
        assert_eq!(binary(U64, -1, BinaryOp::WrappingMul, -1), Ok(1));
        assert_eq!(binary(U64, 0, BinaryOp::WrappingSub, 1), Ok(-1));
        assert_eq!(binary(I32, i32::MAX as i64, BinaryOp::WrappingAdd, 1), Ok(i32::MIN as i64));
        assert_eq!(binary(Prim::Int(64, true), i64::MIN, BinaryOp::WrappingMul, -1), Ok(i64::MIN));
        assert_eq!(binary(U64, -1, BinaryOp::MulOverflows, -1), Ok(1));
        assert_eq!(binary(U64, -1, BinaryOp::MulOverflows, 1), Ok(0));
        assert_eq!(binary(U64, 0, BinaryOp::SubOverflows, 1), Ok(1));
        assert_eq!(convert(I32, Prim::Char, 0xD800), Err(Wrong::DoesNotFit(Prim::Char)));
        assert_eq!(convert(U64, I32, -1), Err(Wrong::DoesNotFit(I32)));
    }

    #[test]
    fn numbers_with_a_point() {
        assert_eq!(from_float(Prim::Int(8, false), -0.5), Ok(0));
        assert_eq!(from_float(Prim::Int(8, false), 256.0), Err(Wrong::DoesNotFit(Prim::Int(8, false))));
        assert_eq!(from_float(U64, 18446744073709549568.0), Ok(-2048));
        assert_eq!(float(32, 0.1f32 as f64, BinaryOp::Add, 0.2f32 as f64), (0.1f32 + 0.2f32) as f64);
        let texts = [(0.1, "0.1"), (1.0, "1.0"), (1e16, "1e+16"), (1.5e-7, "1.5e-07"), (0.00001, "0.00001"), (-0.0, "-0.0"), (5e-324, "5e-324")];
        texts.iter().for_each(|(value, text)| assert_eq!(float_text(*value, false), *text));
        assert_eq!(float_text(0.1f32 as f64, true), "0.1");
    }
}
