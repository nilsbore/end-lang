//! What the functions of the library that are `builtin` do while compiling: the same as those in `runtime.c` and `FunctionWriter::builtin`.
//!
//! What is not in here only works in a program that runs, and `NOT_POSSIBLE` in the tests says why. So a new one is refused until somebody adds it.

use super::{characters, numbers, Bodies};
use super::run::{impossible, stops, Data, Done, Failure, Machine, Value};
use crate::checker::permissions::Passing;
use crate::checker::types::*;

#[derive(Clone, Copy)]
pub struct Native {
    pub call: Call,
    pub extra: Extra,
}

type Call = fn(&mut Machine, &[Value], Extra) -> Done<Value>;

/// What the types say.
#[derive(Clone, Copy)]
pub struct Extra {
    /// Of the first parameter.
    prim: Option<Prim>,
    /// The number of elements of the result, if that is an `Array`.
    count: usize,
}

fn nothing() -> Value {
    Value::Parts(Box::default())
}

fn pair(first: Value, second: Value) -> Value {
    Value::Parts([first, second].into())
}

fn int(value: &Value) -> i64 {
    match value {
        Value::Int(value) => *value,
        other => unreachable!("{:?} is no whole number", other),
    }
}

fn float(value: &Value) -> f64 {
    match value {
        Value::Float(value) => *value,
        other => unreachable!("{:?} is no number", other),
    }
}

fn character(value: &Value) -> char {
    char::from_u32(int(value) as u32).expect("every `char` is one")
}

fn boolean(value: bool) -> Done<Value> {
    Ok(Value::Int(value as i64))
}

/// Of a text, or nothing.
fn position(found: Option<usize>) -> Done<Value> {
    Ok(Value::Int(found.map_or(-1, |at| at as i64)))
}

const HASH_FACTOR: u64 = 0x9e3779b97f4a7c15;
const SECOND_FACTOR: u64 = 0xc4ceb9fe1a85ec53;

/// Like `mixed` in `emit.rs`.
fn mixed(mut hash: u64) -> u64 {
    for factor in [HASH_FACTOR, SECOND_FACTOR] {
        hash = (hash ^ hash >> 32).wrapping_mul(factor);
    }
    hash ^ hash >> 32
}

/// Like `end_hash_string`.
fn text_hash(text: &[u8]) -> u64 {
    let folded = |a: u64| {
        let product = a as u128 * SECOND_FACTOR as u128;
        product as u64 ^ (product >> 64) as u64
    };
    let number = |part: &[u8]| {
        let mut bytes = [0; 8];
        bytes[..part.len()].copy_from_slice(part);
        u64::from_le_bytes(bytes)
    };
    let mut parts = text.chunks_exact(8);
    let hash = parts.by_ref().fold(text.len() as u64 ^ HASH_FACTOR, |hash, part| folded(hash ^ number(part)));
    folded(hash ^ number(parts.remainder()) ^ 0xff51afd7ed558ccd)
}

/// The bytes of a `Vec[u8]`.
fn bytes(machine: &Machine, list: &Value) -> Vec<u8> {
    machine.list(list).iter().map(|byte| int(byte) as u8).collect()
}

/// For those that go through two whole texts.
fn count_texts(machine: &mut Machine, args: &[Value]) -> Done<()> {
    let length: usize = args.iter().filter(|arg| matches!(arg, Value::Object(_))).map(|text| machine.text(text).len()).sum();
    machine.work(length / 16)
}

/// `is_whole_program` is for tests of all this, where programs can print something.
pub fn find(name: &str, params: &[(Ty, Passing)], result: &Ty, is_whole_program: bool) -> Option<Native> {
    let prim = match params.first() {
        Some((Ty::Prim(prim), _)) => Some(*prim),
        _ => None,
    };
    let count = match result {
        Ty::Named(_, args) => args.iter().find_map(|arg| if let Ty::Size(size) = arg { Some(*size as usize) } else { None }),
        _ => None,
    };
    let call = match is_whole_program {
        true => find_shown(name).or_else(|| find_call(name)),
        false => find_call(name),
    };
    Some(Native { call: call?, extra: Extra { prim, count: count.unwrap_or(0) } })
}

fn find_shown(name: &str) -> Option<Call> {
    Some(match name {
        "printLine" => |machine, args, _| {
            let line = machine.text(&args[0]).to_string();
            let shown = machine.shown.as_mut().expect("only whole programs print");
            shown.text.extend(line.bytes().chain([b'\n']));
            Ok(nothing())
        },
        "printErrorLine" => |machine, args, _| {
            let line = machine.text(&args[0]).to_string();
            let shown = machine.shown.as_mut().expect("only whole programs print");
            shown.errors.extend(line.bytes().chain([b'\n']));
            Ok(nothing())
        },
        "shouldStop" => |machine, args, _| {
            let wanted = machine.text(&args[0]).to_string();
            machine.shown.as_mut().expect("only whole programs do that").wanted = Some(wanted);
            Ok(nothing())
        },
        "exit" => |_, args, _| Err(Failure::Exits(int(&args[0]) as i32)),
        "startTask" => |_, args, _| Ok(args[0].clone()),
        _ => return None,
    })
}

fn find_call(name: &str) -> Option<Call> {
    Some(match name {
        "toString" => |machine, args, extra| {
            let value = &args[0];
            let text = match extra.prim {
                Some(Prim::String) => {
                    machine.retain(value);
                    return Ok(value.clone());
                }
                Some(Prim::Bool) => (int(value) != 0).to_string(),
                Some(Prim::Char) => character(value).to_string(),
                Some(Prim::Float(bits)) => numbers::float_text(float(value), bits == 32),
                Some(prim) => numbers::wide(prim, int(value)).to_string(),
                None => return impossible("this has no text"),
            };
            machine.new_text(text)
        },
        // Calls of it are a statement of their own, so this is for the function as a value.
        "panic" => |machine, args, _| stops(machine.text(&args[0])),
        "isWindows" => |machine, _, _| match machine.writer.program.bodies {
            Bodies::Checked(_) => boolean(machine.writer.program.is_for_windows),
            Bodies::Early(_) => impossible("types cannot depend on the system"),
        },
        // These can round in another way than on the computer that runs the program. LLVM does the same if it sees the argument.
        "sin" => |_, args, _| Ok(Value::Float(float(&args[0]).sin())),
        "cos" => |_, args, _| Ok(Value::Float(float(&args[0]).cos())),
        "exp" => |_, args, _| Ok(Value::Float(float(&args[0]).exp())),
        "log" => |_, args, _| Ok(Value::Float(float(&args[0]).ln())),
        "pow" => |_, args, _| Ok(Value::Float(float(&args[0]).powf(float(&args[1])))),
        "mathTan" => |_, args, _| Ok(Value::Float(float(&args[0]).tan())),
        "mathAsin" => |_, args, _| Ok(Value::Float(float(&args[0]).asin())),
        "mathAcos" => |_, args, _| Ok(Value::Float(float(&args[0]).acos())),
        "mathAtan" => |_, args, _| Ok(Value::Float(float(&args[0]).atan())),
        "mathAtan2" => |_, args, _| Ok(Value::Float(float(&args[0]).atan2(float(&args[1])))),
        "mathHypot" => |_, args, _| Ok(Value::Float(float(&args[0]).hypot(float(&args[1])))),
        "mathLog2" => |_, args, _| Ok(Value::Float(float(&args[0]).log2())),
        "mathLog10" => |_, args, _| Ok(Value::Float(float(&args[0]).log10())),
        "mathCbrt" => |_, args, _| Ok(Value::Float(float(&args[0]).cbrt())),
        "sqrt" => |_, args, _| Ok(Value::Float(float(&args[0]).sqrt())),
        "floor" => |_, args, _| Ok(Value::Float(float(&args[0]).floor())),
        "ceil" => |_, args, _| Ok(Value::Float(float(&args[0]).ceil())),
        "mathRound" => |_, args, _| Ok(Value::Float(float(&args[0]).round())),

        "len" => |machine, args, _| Ok(Value::Int(machine.list(&args[0]).len() as i64)),
        "push" => |machine, args, _| {
            machine.work(1)?;
            machine.own_list(&args[0])?.push(args[1].clone());
            Ok(nothing())
        },
        "addInPlace" => |machine, args, _| {
            let Value::Pointer(address) = &args[0] else { unreachable!("{:?} is no address", args[0]) };
            let old = machine.at_mut(address).clone();
            let text = format!("{}{}", machine.text(&old), machine.text(&args[1]));
            let text = machine.new_text(text)?;
            *machine.at_mut(address) = text;
            machine.release(old);
            Ok(nothing())
        },
        "takeLast" => |machine, args, _| match machine.own_list(&args[0])?.pop() {
            Some(value) => Ok(value),
            None => stops("there is no last element in an empty Vec"),
        },
        "swap" => |machine, args, _| {
            let (i, j) = (int(&args[1]), int(&args[2]));
            let Value::Pointer(address) = &args[0] else { unreachable!("{:?} is no address", args[0]) };
            let list = machine.at_mut(address).clone();
            let length = machine.list(&list).len();
            for index in [i, j] {
                if index < 0 || index >= length as i64 {
                    return stops(format!("index {} is outside of the {} elements", index, length));
                }
            }
            if i != j {
                machine.own_list(&args[0])?.swap(i as usize, j as usize);
            }
            Ok(nothing())
        },
        "roomFor" => |machine, _, _| Ok(machine.new_object(Data::List(Vec::new()))),
        "addRange" => |machine, args, _| {
            let (start, end) = (int(&args[2]), int(&args[3]));
            let length = machine.list(&args[1]).len();
            if start < 0 || end > length as i64 {
                return stops(format!("index {} is outside of the {} elements", end, length));
            }
            if start < end {
                let added = machine.list(&args[1])[start as usize..end as usize].to_vec();
                machine.work(added.len())?;
                for value in &added {
                    machine.count_copy(value)?;
                    machine.retain(value);
                }
                machine.own_list(&args[0])?.extend(added);
            }
            Ok(nothing())
        },
        "noElements" => |_, _, _| Ok(nothing()),
        "filled" => |machine, args, extra| {
            machine.work(extra.count)?;
            for _ in 0..extra.count {
                machine.count_copy(&args[0])?;
                machine.retain(&args[0]);
            }
            Ok(Value::Parts(vec![args[0].clone(); extra.count].into()))
        },

        "hash" => |machine, args, extra| {
            count_texts(machine, args)?;
            Ok(Value::Int(match extra.prim {
                Some(Prim::String) => text_hash(machine.text(&args[0]).as_bytes()),
                _ => mixed(int(&args[0]) as u64),
            } as i64))
        },
        "combinedHash" => |_, args, _| Ok(Value::Int(mixed((int(&args[0]) as u64).wrapping_mul(HASH_FACTOR).wrapping_add(int(&args[1]) as u64)) as i64)),
        "firstSlot" => |_, args, _| {
            let spread = (int(&args[0]) as u64).wrapping_mul(HASH_FACTOR);
            Ok(Value::Int((spread as u128 * int(&args[1]) as u32 as u128 >> 64) as i32 as i64))
        },

        "textLength" => |machine, args, _| Ok(Value::Int(machine.text(&args[0]).len() as i64)),
        "bytes" => |machine, args, _| {
            let bytes: Vec<Value> = machine.text(&args[0]).bytes().map(|byte| Value::Int(byte as i64)).collect();
            machine.work(bytes.len())?;
            Ok(machine.new_object(Data::List(bytes)))
        },
        "isCharBoundary" => |machine, args, _| {
            let at = int(&args[1]);
            boolean(at >= 0 && machine.text(&args[0]).is_char_boundary(at as usize))
        },
        "sliceText" => |machine, args, _| {
            let part = machine.text(&args[0])[int(&args[1]) as usize..int(&args[2]) as usize].to_string();
            machine.new_text(part)
        },
        "charAt" => |machine, args, _| {
            let c = machine.text(&args[0])[int(&args[1]) as usize..].chars().next();
            Ok(Value::Int(c.expect("only for positions that were checked") as i64))
        },
        "findText" => |machine, args, _| {
            count_texts(machine, args)?;
            position(machine.text(&args[0]).find(machine.text(&args[1])))
        },
        "findLastText" => |machine, args, _| {
            count_texts(machine, args)?;
            position(machine.text(&args[0]).rfind(machine.text(&args[1])))
        },
        "containsText" => |machine, args, _| {
            count_texts(machine, args)?;
            boolean(machine.text(&args[0]).contains(machine.text(&args[1])))
        },
        "startsWith" => |machine, args, _| boolean(machine.text(&args[0]).starts_with(machine.text(&args[1]))),
        "endsWith" => |machine, args, _| boolean(machine.text(&args[0]).ends_with(machine.text(&args[1]))),
        "splitAt" => |machine, args, _| {
            count_texts(machine, args)?;
            if machine.text(&args[1]).is_empty() {
                return stops("a text cannot be split at an empty text");
            }
            let parts: Vec<String> = machine.text(&args[0]).split(machine.text(&args[1])).map(str::to_string).collect();
            machine.work(parts.len())?;
            let parts = parts.into_iter().map(|part| machine.new_text(part)).collect::<Done<Vec<_>>>()?;
            Ok(machine.new_object(Data::List(parts)))
        },
        "joined" => |machine, args, _| {
            let parts: Vec<&str> = machine.list(&args[0]).iter().map(|part| machine.text(part)).collect();
            let count = parts.len();
            let text = parts.join(machine.text(&args[1]));
            machine.work(count)?;
            machine.new_text(text)
        },
        "upperText" => |machine, args, _| {
            let text = characters::upper_text(machine.text(&args[0]));
            machine.new_text(text)
        },
        "lowerText" => |machine, args, _| {
            let text = characters::lower_text(machine.text(&args[0]));
            machine.new_text(text)
        },
        "trimmed" => |machine, args, _| {
            let mut text = machine.text(&args[0]);
            if int(&args[1]) != 0 {
                text = text.trim_start_matches(characters::is_whitespace);
            }
            if int(&args[2]) != 0 {
                text = text.trim_end_matches(characters::is_whitespace);
            }
            let text = text.to_string();
            machine.new_text(text)
        },
        "fromChars" => |machine, args, _| {
            let text: String = machine.list(&args[0]).iter().map(character).collect();
            machine.work(text.len())?;
            machine.new_text(text)
        },
        "validBytes" => |machine, args, _| {
            let bytes = bytes(machine, &args[0]);
            machine.work(bytes.len())?;
            Ok(Value::Int(std::str::from_utf8(&bytes).map_or_else(|error| error.valid_up_to(), str::len) as i64))
        },
        "textOf" => |machine, args, _| {
            let bytes = bytes(machine, &args[0]);
            machine.work(bytes.len())?;
            machine.new_text(String::from_utf8(bytes).expect("only for bytes that were checked"))
        },
        "fromUtf8Lossy" => |machine, args, _| {
            let bytes = bytes(machine, &args[0]);
            machine.work(bytes.len())?;
            machine.new_text(String::from_utf8_lossy(&bytes))
        },
        "tryToInt" => |machine, args, _| {
            let found = machine.text(&args[0]).parse::<i64>().ok();
            Ok(pair(Value::Int(found.is_some() as i64), Value::Int(found.unwrap_or(0))))
        },
        "tryToFloat" => |machine, args, _| {
            let text = machine.text(&args[0]);
            let is_plain = text.bytes().all(|byte| b"0123456789+-.eE".contains(&byte));
            let found = if is_plain { text.parse::<f64>().ok() } else { None };
            Ok(pair(Value::Int(found.is_some() as i64), Value::Float(found.unwrap_or(0.0))))
        },

        "fixedText" => |machine, args, _| {
            let text = numbers::fixed_text(float(&args[0]), int(&args[1]) as usize);
            machine.new_text(text)
        },

        "graphemeEnd" => |machine, args, _| {
            let (start, end) = (int(&args[1]) as usize, int(&args[2]) as usize);
            let found = start + characters::grapheme_end(&machine.text(&args[0])[start..end]);
            machine.work((found - start) / 16)?;
            Ok(Value::Int(found as i64))
        },
        "graphemeStart" => |machine, args, _| {
            let (start, end) = (int(&args[1]) as usize, int(&args[2]) as usize);
            machine.work(end - start)?;
            Ok(Value::Int((start + characters::last_grapheme(&machine.text(&args[0])[start..end])) as i64))
        },

        "isAlphabetic" => |_, args, _| boolean(characters::is_alphabetic(character(&args[0]))),
        "isNumeric" => |_, args, _| boolean(characters::is_numeric(character(&args[0]))),
        "isWhitespace" => |_, args, _| boolean(characters::is_whitespace(character(&args[0]))),
        "isUppercase" => |_, args, _| boolean(characters::is_uppercase(character(&args[0]))),
        "isLowercase" => |_, args, _| boolean(characters::is_lowercase(character(&args[0]))),
        "upperCase" => |_, args, _| Ok(Value::Int(characters::upper(character(&args[0])) as i64)),
        "lowerCase" => |_, args, _| Ok(Value::Int(characters::lower(character(&args[0])) as i64)),

        // Of `std.random`, whose numbers are the same everywhere if they start with the same one.
        "randomStep" => |_, args, _| {
            let mut state = [0; 4];
            state.iter_mut().zip(args).for_each(|(part, arg)| *part = int(arg) as u64);
            let [mut a, mut b, mut c, mut d] = state;
            let value = b.wrapping_mul(5).rotate_left(7).wrapping_mul(9);
            let shifted = b << 17;
            c ^= a;
            d ^= b;
            b ^= c;
            a ^= d;
            c ^= shifted;
            d = d.rotate_left(45);
            Ok(Value::Parts([value, a, b, c, d].map(|part| Value::Int(part as i64)).into()))
        },
        "mixed" => |_, args, _| {
            let mut value = (int(&args[0]) as u64).wrapping_add(HASH_FACTOR);
            value = (value ^ value >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
            value = (value ^ value >> 27).wrapping_mul(0x94d049bb133111eb);
            Ok(Value::Int((value ^ value >> 31) as i64))
        },
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// With the reason, for each kind.
    const NOT_POSSIBLE: [&[&str]; 4] = [
        // They reach something outside of the program, or have another result each time.
        &[
            "printLine", "printErrorLine", "exit", "shouldStop", "tryReadLine", "args", "programPath", "pathKind", "tryReadFile", "tryReadBytes", "tryWriteBytes",
            "tryWriteFile", "tryRemoveFile", "tryRemoveDirectory", "tryListDirectory", "tryMakeDirectory", "tryOpen", "fileLine", "fileWrite", "fileBytes",
            "fileWriteBytes", "fileClose", "fileRelease", "clock", "sleepFor", "systemTime", "localOffset", "findVariable", "runProcess", "systemRandom", "randomText", "uniqueNumber",
        ],
        // Threads, and what the runtime keeps for them
        &[
            "startTask", "taskResult", "changeParts", "newReceiver", "senderOf", "channelGetWithin", "hasTimedOut", "channelPut", "channelIsOpen", "channelGet",
            "startTimer", "stopTimer", "weakOf", "strongOf",
        ],
        // It would have to run when the program releases the value.
        &["cleanupWith"],
        // Only the computer that runs the program knows.
        &["threadCount"],
    ];

    #[test]
    fn everybody_has_decided_about_each_builtin() {
        let library = std::fs::read_dir("src/library").unwrap().map(|entry| entry.unwrap().path());
        let texts = library.filter(|path| path.extension().map_or(false, |extension| extension == "end")).map(|path| std::fs::read_to_string(path).unwrap());
        let mut count = 0;
        for text in texts.chain([crate::checker::PRELUDE_SOURCE.to_string()]) {
            let lines: Vec<&str> = text.lines().collect();
            for at in (0..lines.len()).filter(|at| lines[*at].ends_with("= builtin")) {
                // Some have their parameters in lines of their own.
                let start = lines[..=at].iter().rev().find(|line| line.starts_with("def ") || line.starts_with("export def ")).unwrap();
                let start = start.trim_start_matches("export ").trim_start_matches("def ");
                let start = if start.starts_with('(') { start.split_once(").").unwrap().1 } else { start };
                let name = start.split('(').next().unwrap().rsplit('.').next().unwrap();
                let (is_possible, is_not) = (find_call(name).is_some(), NOT_POSSIBLE.iter().any(|names| names.contains(&name)));
                assert!(is_possible != is_not, "`{}` belongs into `find_call`, or else into `NOT_POSSIBLE`", name);
                count += 1;
            }
        }
        assert!(count > 100, "only {} found", count);
    }
}
