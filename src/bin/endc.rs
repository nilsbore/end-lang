//! The compiler, for a file or a directory with modules.

fn main() -> std::process::ExitCode {
    end_lang::endc(std::env::args().skip(1).collect())
}
