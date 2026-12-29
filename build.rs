//! Gives the compiler a name for exactly this version of itself, `END_COMPILER`. What it keeps in the cache is only good for the same one.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};

fn main() {
    let mut files = vec![PathBuf::from("Cargo.toml"), PathBuf::from("Cargo.lock")];
    add(Path::new("src"), &mut files);
    files.sort();
    let mut hasher = DefaultHasher::new();
    for file in &files {
        // There is no `Cargo.lock` in a package from somewhere else.
        (file, std::fs::read(file).unwrap_or_default()).hash(&mut hasher);
    }
    println!("cargo::rerun-if-changed=src");
    println!("cargo::rerun-if-changed=Cargo.toml");
    println!("cargo::rerun-if-changed=Cargo.lock");
    println!("cargo::rustc-env=END_COMPILER={:016x}", hasher.finish());
}

fn add(directory: &Path, files: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(directory).expect("the source is there") {
        let path = entry.expect("the source can be read").path();
        if path.is_dir() {
            add(&path, files);
        } else {
            files.push(path);
        }
    }
}
