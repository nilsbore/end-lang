//! The tool for packages: makes, builds, runs and tests them, and helps editors.

fn main() -> std::process::ExitCode {
    end_lang::dacapo(std::env::args().skip(1).collect())
}
