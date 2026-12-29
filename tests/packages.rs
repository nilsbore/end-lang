//! Programs that are made of several packages, some of them from git repositories.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

/// Such as `file:///C:/work` on Windows.
fn url_of(path: &Path) -> String {
    let path = path.display().to_string().replace('\\', "/");
    format!("file://{}{}", if path.starts_with('/') { "" } else { "/" }, path)
}

/// Packages, repositories and a cache of their own.
struct World {
    directory: TempDir,
}

impl World {
    fn new() -> World {
        World { directory: tempfile::tempdir().unwrap() }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.directory.path().join(name)
    }

    fn write(&self, name: &str, files: &[(&str, &str)]) {
        for (file, text) in files {
            let path = self.path(name).join(file);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text.replace("REPOS", &url_of(self.directory.path()))).unwrap();
        }
    }

    fn git(&self, name: &str, arguments: &[&str]) {
        let mut command = Command::new("git");
        command.args(["-c", "user.name=test", "-c", "user.email=test@example.org", "-c", "commit.gpgsign=false"]);
        command.args(["-c", "tag.gpgsign=false"]).args(arguments).current_dir(self.path(name));
        let output = command.output().unwrap();
        assert!(output.status.success(), "{:?}: {}", arguments, String::from_utf8_lossy(&output.stderr));
    }

    /// Commit these files, and add a tag.
    fn release(&self, name: &str, tag: &str, files: &[(&str, &str)]) {
        self.write(name, files);
        if !self.path(name).join(".git").is_dir() {
            self.git(name, &["init", "--quiet"]);
        }
        self.git(name, &["add", "-A"]);
        self.git(name, &["commit", "--quiet", "--allow-empty", "-m", tag]);
        // Both kinds of tags work.
        match tag.starts_with('v') {
            true => self.git(name, &["tag", "-f", "-m", "with a message", tag]),
            false => self.git(name, &["tag", "-f", tag]),
        }
    }

    /// The exit code, and everything that was printed.
    fn compiler(&self, name: &str, arguments: &[&str]) -> (i32, String) {
        let output = Command::new(env!("CARGO_BIN_EXE_dacapo"))
            .args(arguments)
            .env("END_CACHE", self.path("cache"))
            .current_dir(self.path(name))
            .output()
            .unwrap();
        let text = [output.stdout, output.stderr].concat();
        (output.status.code().unwrap(), String::from_utf8(text).unwrap())
    }

    #[track_caller]
    fn prints(&self, name: &str, expected: &str) {
        assert_eq!(self.compiler(name, &["run", "--opt=0"]), (0, expected.to_string()));
    }

    #[track_caller]
    fn fails(&self, name: &str, message: &str) {
        let (code, printed) = self.compiler(name, &["check", "--error-format=short"]);
        assert!(code == 1 && printed.contains(message), "expected: {}\nfound: {} {}", message, code, printed);
    }

    fn read(&self, name: &str) -> String {
        fs::read_to_string(self.path(name)).unwrap()
    }
}

/// A library that says which version it is.
fn says(name: &str, version: &str, dependencies: &str) -> Vec<(&'static str, String)> {
    vec![
        ("dacapo.toml", format!("name = \"{}\"\nversion = \"{}\"\n[dependencies]\n{}", name, version, dependencies)),
        ("mod.end", format!("export def {}() -> String = \"{} {}\"\n", name, name, version)),
    ]
}

fn parts<'a>(files: &'a [(&'static str, String)]) -> Vec<(&'a str, &'a str)> {
    files.iter().map(|(name, text)| (*name, &text[..])).collect()
}

fn app(dependencies: &str) -> String {
    format!("name = \"app\"\n[dependencies]\n{}", dependencies)
}

#[test]
fn folders_are_dependencies() {
    let world = World::new();
    world.write("shapes", &[
        ("dacapo.toml", "name = \"shapes\"\nversion = \"0.1.0\"\n[dependencies]\nnumbers = { path = \"../numbers\" }"),
        ("mod.end", "export from circle import Circle, area\nexport from numbers import double\n\
                     from circle import helper\nexport def kind() -> String = helper()"),
        // `value` is also a module of the program, and `helper` a function of it.
        ("circle.end", "from value import pi\nexport def type Circle = {private radius: i32}\n\
                        export def Circle.new(radius: i32) -> Circle = {radius = radius}\n\
                        export def area(c: Circle) -> i32 = pi * c.radius * c.radius\n\
                        export def helper() -> String = \"round\"\n\
                        export def broken(v: Vec[i32]) -> i32 = v[9]\n\
                        def (ToString & Circle).toString(self: Circle) -> String = \"O\""),
        ("value.end", "export def pi: i32 = 3"),
        // Only for running it alone, so this mistake does not matter to others.
        ("main.end", "def main() -> () = nonsense"),
        // Not a part of the package
        ("other/dacapo.toml", "name = \"other\""),
        ("other/mod.end", "nonsense"),
    ]);
    world.write("numbers", &[
        ("dacapo.toml", "name = \"numbers\""),
        ("mod.end", "export from value import double\nexport def crash(v: Vec[i32]) -> i32 = v[9]"),
        ("value.end", "export def double(n: i32) -> i32 = n * 2"),
    ]);
    let program = "from circles import Circle, area, double, kind\nfrom value import helper\n\
                   def main() -> () = print((Circle.new(2), area(Circle.new(double(1))), kind() + helper()))";
    world.write("app", &[
        ("dacapo.toml", "name = \"app\"\n\n[dependencies]\ncircles = { path = \"../shapes\" } # another name"),
        ("main.end", program),
        ("value.end", "export def helper() -> String = \"!\""),
    ]);
    world.prints("app", "(O, 12, round!)\n");
    // From a directory inside of it, and as a path
    fs::create_dir_all(world.path("app/some/where")).unwrap();
    world.prints("app/some/where", "(O, 12, round!)\n");
    assert_eq!(world.compiler("numbers", &["run", "../app"]).1, "(O, 12, round!)\n");
    // Without anything from git, there is nothing to lock.
    assert!(!world.path("app/dacapo.lock").exists() && !world.path("cache/packages").exists());
    assert!(world.compiler("app", &["build"]).0 == 0 && world.path(&format!("app/target/debug/app{}", std::env::consts::EXE_SUFFIX)).is_file());
    assert!(world.compiler("numbers", &["run"]).1.contains("`numbers` has no main.end"));

    let fails = |main: &str, message: &str| {
        world.write("app", &[("main.end", main)]);
        world.fails("app", message);
    };
    fails("from circles.circle import broken", "main.end:1:6: error: import from `circles`, since other packages only see");
    fails("from circles import broken", "module `circles` does not define `broken`");
    fails("from circles import helper", "`export from circle`");
    fails("from shapes import Circle", "there is no module `shapes`");
    fails("from numbers import double", "there is no module `numbers`");
    fails("from circles import Circle\ndef f(c: Circle) -> i32 = c.radius", "private to the module `shapes.circle`");
    fails("from circles import Circle\ndef (ToString & Circle).toString(self: Circle) -> String = \"\"", "must be defined in this module");
    // Where something went wrong does not depend on where the package is.
    world.write("app", &[
        ("dacapo.toml", "name = \"app\"\n[dependencies]\nnumbers = { path = \"../numbers\" }"),
        ("main.end", "from numbers import crash\ndef main() -> () = print(crash([1]))"),
    ]);
    let (code, printed) = world.compiler("app", &["run"]);
    assert!(code == 101 && printed.starts_with("numbers/mod.end:2:40: "), "{}", printed);
    // Mistakes in a dependency are shown there.
    world.write("numbers", &[("value.end", "export def double(n: i32) -> i32 = m")]);
    world.fails("app", "numbers/value.end:1:36: error");
}

#[test]
fn packages_can_need_each_other() {
    let world = World::new();
    world.write("a", &[
        ("dacapo.toml", "name = \"a\"\n[dependencies]\nb = { path = \"../b\" }"),
        ("mod.end", "from b import odd\nexport def even(n: i32) -> bool = if n == 0: true else: odd(n - 1)"),
        ("main.end", "from mod import even\nfrom b import odd\ndef main() -> () = print((even(10), odd(10)))"),
    ]);
    world.write("b", &[
        ("dacapo.toml", "name = \"b\"\n[dependencies]\na = { path = \"../a\" }"),
        ("mod.end", "from a import even\nexport def odd(n: i32) -> bool = if n == 0: false else: even(n - 1)"),
    ]);
    world.prints("a", "(true, false)\n");
    // Names that are only passed on in a circle do not exist.
    world.write("a", &[("mod.end", "export from b import x")]);
    world.write("b", &[("mod.end", "export from a import x")]);
    world.fails("a", "module `b` does not define `x`");
}

#[test]
fn the_highest_version_that_is_asked_for_is_used() {
    let world = World::new();
    for version in ["v1.0.0", "v1.2.0", "1.3.0", "v1.10.0", "v2.0.0"] {
        world.release("low", version, &parts(&says("low", version.trim_start_matches('v'), "")));
    }
    world.release("mid", "v0.1.0", &[
        ("dacapo.toml", "name = \"mid\"\nversion = \"0.1.0\"\n[dependencies]\nlow = { git = \"REPOS/low\", version = \"1.3.0\" }"),
        ("mod.end", "export from low import low"),
    ]);
    let main = "from low import low\nfrom middle import both\ndef main() -> () = print((low(), both()))";
    world.write("app", &[
        ("dacapo.toml", &app("low = { git = \"REPOS/low.git/\", version = \"1.2.0\" }\nmid = { git = \"REPOS/mid\", version = \"0.1.0\" }")),
        ("main.end", main),
        ("middle.end", "from mid import low\nexport def both() -> String = low()"),
    ]);
    world.fails("app", "cannot read file://");
    assert!(!world.path("app/dacapo.lock").exists());
    // Both ways to write it are the same repository.
    fs::rename(world.path("low"), world.path("low.git")).unwrap();
    let (code, printed) = world.compiler("app", &["run"]);
    assert!(code == 0 && printed.starts_with("(low 1.3.0, low 1.3.0)\n"), "{}", printed);
    fs::rename(world.path("low.git"), world.path("low")).unwrap();
    fs::remove_dir_all(world.path("cache")).unwrap();
    fs::remove_file(world.path("app/dacapo.lock")).unwrap();
    world.write("app", &[(
        "dacapo.toml",
        &app("low = { git = \"REPOS/low\", version = \"1.2.0\" }\nmid = { git = \"REPOS/mid\", version = \"0.1.0\" }"),
    )]);
    let (code, printed) = world.compiler("app", &["run"]);
    assert!(code == 0 && printed.starts_with("(low 1.3.0, low 1.3.0)\n"), "{}", printed);
    assert!(printed.contains("downloading mid 0.1.0") && !printed.contains("1.10.0"), "{}", printed);

    // Only what is used is in the lock file. With that, nothing is needed from outside.
    let lock = world.read("app/dacapo.lock");
    assert_eq!(lock.matches("[[package]]").count(), 2, "{}", lock);
    assert!(lock.contains("version = \"1.3.0\"") && lock.contains("low 1.2.0\""), "{}", lock);
    fs::rename(world.path("low"), world.path("gone")).unwrap();
    fs::rename(world.path("mid"), world.path("gone-too")).unwrap();
    world.prints("app", "(low 1.3.0, low 1.3.0)\n");
    assert_eq!(world.read("app/dacapo.lock"), lock);

    // Lower again, once nobody needs more.
    fs::rename(world.path("gone"), world.path("low")).unwrap();
    world.write("app", &[
        ("dacapo.toml", &app("low = { git = \"REPOS/low\", version = \"1.0.0\" }")),
        ("middle.end", "export def both() -> String = \"\""),
    ]);
    let (_, printed) = world.compiler("app", &["run"]);
    assert!(printed.starts_with("(low 1.0.0, )\n"), "{}", printed);
    assert_eq!(world.read("app/dacapo.lock").matches("[[package]]").count(), 1);
    world.write("app", &[("dacapo.toml", &app("")), ("main.end", "def main() -> () = print(1)")]);
    world.prints("app", "1\n");
    assert!(!world.read("app/dacapo.lock").contains("[[package]]"));
}

#[test]
fn versions_that_are_not_used_can_ask_for_something() {
    // Old versions count for what is asked, but are not looked at again once there is a lock file.
    let world = World::new();
    world.release("low", "v1.1.0", &parts(&says("low", "1.1.0", "")));
    world.release("low", "v1.5.0", &parts(&says("low", "1.5.0", "")));
    let low = |version: &str| format!("low = {{ git = \"REPOS/low\", version = \"{}\" }}", version);
    world.release("mid", "v1.0.0", &parts(&says("mid", "1.0.0", &low("1.5.0"))));
    world.release("mid", "v1.1.0", &parts(&says("mid", "1.1.0", &low("1.1.0"))));
    world.release("other", "v1.0.0", &parts(&says("other", "1.0.0", "mid = { git = \"REPOS/mid\", version = \"1.0.0\" }")));
    world.write("app", &[
        ("dacapo.toml", &app(&format!(
            "{}\nmid = {{ git = \"REPOS/mid\", version = \"1.1.0\" }}\nother = {{ git = \"REPOS/other\", version = \"1.0.0\" }}",
            low("1.1.0")
        ))),
        ("main.end", "from low import low\nfrom mid import mid\ndef main() -> () = print((low(), mid()))"),
    ]);
    let (_, printed) = world.compiler("app", &["run"]);
    assert!(printed.starts_with("(low 1.5.0, mid 1.1.0)\n"), "{}", printed);
    for name in ["low", "mid", "other"] {
        fs::rename(world.path(name), world.path(&format!("no-{}", name))).unwrap();
    }
    world.prints("app", "(low 1.5.0, mid 1.1.0)\n");
}

#[test]
fn released_versions_do_not_change() {
    let world = World::new();
    world.release("low", "v1.0.0", &parts(&says("low", "1.0.0", "")));
    world.write("app", &[
        ("dacapo.toml", &app("low = { git = \"REPOS/low\", version = \"1.0.0\" }")),
        ("main.end", "from low import low\ndef main() -> () = print(low())"),
    ]);
    assert_eq!(world.compiler("app", &["run"]).0, 0);
    world.release("low", "v1.0.0", &[("mod.end", "export def low() -> String = \"something else\"")]);
    // It is still there.
    world.prints("app", "low 1.0.0\n");
    // Somebody else, who has the lock file, but not the package
    fs::remove_dir_all(world.path("cache")).unwrap();
    world.fails("app", "dacapo.toml:3:1: error: version 1.0.0 of");
    world.fails("app", "was changed after it was released");
    // This says that it is fine.
    fs::remove_file(world.path("app/dacapo.lock")).unwrap();
    let (_, printed) = world.compiler("app", &["run"]);
    assert!(printed.starts_with("something else\n"), "{}", printed);

    fs::write(world.path("app/dacapo.lock"), "asked = 1\n[[package]]\nname = 1").unwrap();
    world.fails("app", "dacapo.lock is damaged");
    let lock = "asked = []\n[[package]]\nname = \"low\"\ngit = \"a\"\nversion = \"1.0.0\"\ncommit = \"../../../../../../../../../../../../../../..\"";
    fs::write(world.path("app/dacapo.lock"), lock).unwrap();
    world.fails("app", "dacapo.lock is damaged");
}

#[test]
fn packages_that_do_not_fit_are_refused() {
    let world = World::new();
    for version in ["1.0.0", "2.0.0", "0.1.0", "0.2.0"] {
        world.release("low", &format!("v{}", version), &parts(&says("low", version, "")));
    }
    let low = |version: &str| format!("low = {{ git = \"REPOS/low\", version = \"{}\" }}", version);
    world.release("mid", "v1.0.0", &parts(&says("mid", "1.0.0", &low("2.0.0"))));
    let mid = "mid = { git = \"REPOS/mid\", version = \"1.0.0\" }";
    world.write("app", &[("main.end", "def main() -> () = print(1)")]);
    let fails = |manifest: &str, message: &str| {
        world.write("app", &[("dacapo.toml", manifest)]);
        world.fails("app", message);
    };
    fails(&app(&format!("{}\n{}", low("1.0.0"), mid)), "there can only be one `low`, but `app` needs version 1.0.0, and `mid` needs version 2.0.0");
    fails(&app(&low("1.1.0")), "has no version 1.1.0. It has 2.0.0, 1.0.0, 0.2.0, 0.1.0");
    world.write("folder", &parts(&says("low", "1.0.0", "")));
    fails(&app(&format!("low = {{ path = \"../folder\" }}\n{}", mid)), "which are different packages");

    // What a release is missing
    world.release("wrong", "v1.0.0", &[("dacapo.toml", "name = \"wrong\"\nversion = \"1.0.1\""), ("mod.end", "")]);
    world.release("wrong", "v1.1.0", &[("dacapo.toml", "name = \"wrong\"\n[dependencies]\nlow = { path = \"../folder\" }")]);
    world.release("wrong", "v1.2.0", &[("dacapo.toml", "name = 1")]);
    let wrong = |version: &str| app(&format!("wrong = {{ git = \"REPOS/wrong\", version = \"{}\" }}", version));
    fails(&wrong("1.0.0"), "dacapo.toml:3:1: error: the tag for version 1.0.0 of `wrong` has the version 1.0.1");
    fails(&wrong("1.1.0"), "`wrong` was downloaded, so its dependencies cannot be folders");
    fails(&wrong("1.2.0"), "dacapo.toml:1:8: error: the name should be a text");
    world.release("empty", "v1.0.0", &[("readme", "")]);
    fails(&app("empty = { git = \"REPOS/empty\", version = \"1.0.0\" }"), "has no dacapo.toml");
    world.write("no_library", &[("dacapo.toml", "name = \"no_library\""), ("main.end", "")]);
    fails(&app("x = { path = \"../no_library\" }"), "`x` has no mod.end");

    // Mistakes in the file itself
    fails("nam = \"app\"", "dacapo.toml:1:1: error: unknown key `nam`");
    fails("version = \"1.0.0\"", "the package needs a name");
    fails("name = \"é\"\nversion = \"1.0\"", "dacapo.toml:1:8: error: `é` cannot be written in an import");
    fails("name = \"my-app\"", "Use letters, digits and `_`");
    fails("name = \"match\"", "`match` has another meaning");
    fails("name = \"app\"\nversion = \"1.0\"", "dacapo.toml:2:11: error: a version is a text with three numbers");
    fails("name = \"app\"\nversion = \"1.02.0\"", "a version is a text with three numbers");
    fails("name = \"app", "dacapo.toml:1:");
    fails(&app("low = \"1.0.0\""), "dacapo.toml:3:1: error: `low` should be `{ path = ");
    fails(&app("low = { path = \"../folder\", version = \"1.0.0\" }"), "which has no versions");
    fails(&app("low = { git = \"REPOS/low\" }"), "`low` needs a version");
    fails(&app("low = { git = \"REPOS/low\", version = \"1.0.0\", branch = \"x\" }"), "unknown key `branch`");
    fails(&app("low = { path = \"../nowhere\" }"), "there is no dacapo.toml in");
    for url in ["ext::sh -c touch% pwned", "--upload-pack=touch pwned", "/tmp", "http://example.org"] {
        fails(&app(&format!("low = {{ git = \"{}\", version = \"1.0.0\" }}", url)), "should start with `https://`");
    }
    world.write("app", &[("low.end", "")]);
    fails(&app("low = { path = \"../folder\" }"), "`low` is also a module of this package");
}

#[test]
fn dependencies_can_be_added() {
    let world = World::new();
    world.release("low", "v1.0.0", &parts(&says("low", "1.0.0", "")));
    world.release("low", "v1.9.0", &parts(&says("low", "1.9.0", "")));
    world.write("folder", &parts(&says("near", "1.0.0", "")));
    let before = "# My program\nname = \"app\"   # with a comment\n";
    world.write("app", &[("dacapo.toml", before), ("main.end", "def main() -> () = print(1)")]);
    let url = url_of(&world.path("low"));
    let (code, printed) = world.compiler("app", &["add", &url]);
    assert!(code == 0 && printed.contains("`low` was added: { git = "), "{}", printed);
    let expected = format!("{}\n[dependencies]\nlow = {{ git = \"{}\", version = \"1.9.0\" }}\n", before, url);
    assert_eq!(world.read("app/dacapo.toml"), expected);
    assert!(world.read("app/dacapo.lock").contains("1.9.0"));

    world.release("low", "v1.10.0", &parts(&says("low", "1.10.0", "")));
    assert!(world.compiler("app", &["add", &url]).1.contains("`low` is now { git = "));
    assert_eq!(world.read("app/dacapo.toml"), expected.replace("1.9.0", "1.10.0"));
    assert!(world.compiler("app", &["add", &url]).1.contains("is there already"));

    fs::create_dir_all(world.path("app/inside")).unwrap();
    assert_eq!(world.compiler("app/inside", &["add", "../../folder", "nearby"]).0, 0);
    assert!(world.read("app/dacapo.toml").ends_with("nearby = { path = \"inside/../../folder\" }\n"));
    world.write("app", &[("main.end", "from nearby import near\nfrom low import low\ndef main() -> () = print(near() + low())")]);
    world.prints("app", "near 1.0.0low 1.10.0\n");

    // Nothing changes if it does not work.
    let before = world.read("app/dacapo.toml");
    world.write("bad", &[("dacapo.toml", "name = \"bad\"")]);
    assert!(world.compiler("app", &["add", "../bad"]).1.contains("`bad` has no mod.end"));
    assert!(world.compiler("app", &["add", "../folder", "my-name"]).1.contains("cannot be written in an import"));
    assert!(world.compiler("app", &["add", "example.org/x"]).1.contains("An address starts with `https://`"));
    assert!(world.compiler(".", &["add", "folder"]).1.contains("there is no dacapo.toml here"));
    assert_eq!(world.compiler("app", &["add"]).0, 2);
    assert_eq!(world.read("app/dacapo.toml"), before);
}

/// The packages in `examples`.
#[test]
fn the_examples_are_packages() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    let world = World::new();
    for name in ["gui", "todo", "settings", "runner", "sqlite", "gtk", "gui_gtk", "todo_gtk"] {
        let path = examples.join(name);
        assert_eq!(world.compiler(".", &["check", path.to_str().unwrap()]), (0, String::new()));
    }
}

#[test]
fn new_packages_work() {
    let world = World::new();
    assert_eq!(world.compiler(".", &["new", "app"]), (0, "made the package `app` in app\n".to_string()));
    assert_eq!(world.compiler(".", &["new", "libs/shapes", "--lib"]).0, 0);
    world.prints("app", "Hello, world!\n");
    for name in ["app", "libs/shapes"] {
        let (code, printed) = world.compiler(name, &["test"]);
        assert!(code == 0 && printed.contains("the greeting has the name"), "{}", printed);
    }
    let built = world.compiler("app", &["build", "--release"]);
    assert_eq!(built, (0, format!("built target/release/app{}\n", std::env::consts::EXE_SUFFIX)));
    for (name, message) in [("app", "exists"), ("my-app", "cannot be written in an import"), ("", "cannot be written")] {
        let (code, printed) = world.compiler(".", &["new", name]);
        assert!(code == 1 && printed.contains(message), "{}", printed);
    }
    // Tests of a dependency are not run, and may be wrong. Neither is a directory with tests.
    assert_eq!(world.compiler("app", &["add", "../libs/shapes"]).0, 0);
    world.write("libs/shapes", &[
        ("mod.end", "export def area() -> i32 = 4\ndef test \"wrong\" = assertEqual(area(), 5)\ndef test \"bad\" = nonsense"),
        ("tests/more.end", "nonsense"),
    ]);
    world.write("app", &[
        ("main.end", "from shapes import area\nfrom math import half\ndef main() -> () = print(half(area()))"),
        ("math.end", "export def half(n: i32) -> i32 = n / 2\ndef private() -> i32 = 1\ndef test \"private\" = assertEqual(private(), 1)"),
        ("tests/half.end", "from math import half\ndef test \"half\" = assertEqual(half(4), 2)"),
    ]);
    world.prints("app", "2\n");
    let (code, printed) = world.compiler("app", &["test"]);
    assert!(code == 0 && printed.starts_with("running 2 tests\nok      math: private\nok      half: half\n"), "{}", printed);
    // Mistakes in tests are only looked at by `check` and `test`.
    world.write("app", &[("tests/half.end", "def test \"x\" = nonsense")]);
    world.prints("app", "2\n");
    world.fails("app", "tests/half.end:1:16: error");
}

#[test]
fn programs_are_formatted() {
    let world = World::new();
    assert_eq!(world.compiler(".", &["new", "app"]).0, 0);
    // A new package needs nothing.
    assert_eq!(world.compiler("app", &["format", "--check"]), (0, String::new()));
    let (untidy, tidy) = ("def f( )->i32=1", "def f() -> i32 = 1\n");
    world.write("app", &[("math.end", untidy), ("tests/more.end", untidy), ("other/dacapo.toml", "name = \"other\""), ("other/mod.end", untidy)]);
    let listed = "math.end\ntests/more.end\n".to_string();
    assert_eq!(world.compiler("app", &["format", "--check"]), (1, listed.clone()));
    assert_eq!(world.read("app/math.end"), untidy);
    assert_eq!(world.compiler("app", &["format"]), (0, listed));
    assert_eq!((world.read("app/math.end"), world.read("app/tests/more.end")), (tidy.to_string(), tidy.to_string()));
    // Another package.
    assert_eq!(world.read("app/other/mod.end"), untidy);
    assert_eq!(world.compiler("app", &["format"]), (0, String::new()));
    assert_eq!(world.compiler(".", &["format", "app/other/mod.end"]), (0, "app/other/mod.end\n".to_string()));
    // One that cannot be read stays as it is, and the others are done.
    world.write("app", &[("math.end", "def f( = 1"), ("tests/more.end", untidy)]);
    let (code, printed) = world.compiler("app", &["format"]);
    assert!(code == 1 && printed.contains("math.end:1:") && printed.contains("tests/more.end\n"), "{}", printed);
    assert_eq!((world.read("app/math.end").as_str(), world.read("app/tests/more.end").as_str()), ("def f( = 1", tidy));
    assert_eq!(world.compiler("app", &["format", "--fast"]).0, 2);
}

/// What we write in this repository.
#[test]
fn the_examples_are_formatted() {
    let world = World::new();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut paths = vec![root.join("src/checker/prelude.end"), root.join("src/library"), root.join("tests/library")];
    paths.extend(fs::read_dir(root.join("examples")).unwrap().map(|entry| entry.unwrap().path()));
    for path in paths {
        // An early sketch of a different syntax.
        if !path.ends_with("simplified.end") {
            assert_eq!(world.compiler(".", &["format", "--check", path.to_str().unwrap()]), (0, String::new()), "{}", path.display());
        }
    }
}

/// What a module with C code needs, whose function gives this.
fn in_c(name: &str, manifest: &str, value: &str) -> Vec<(&'static str, String)> {
    vec![
        ("dacapo.toml", format!("name = \"{}\"\n{}", name, manifest)),
        ("mod.end", format!("from raw import get\nexport def {}() -> i32 = get()\n", name)),
        ("raw.end", "export def get() -> i32 = c\n".to_string()),
        ("raw.c", format!("#include \"raw.end.h\"\n{}\nint32_t raw_get(void) {{ return VALUE; }}\n", value)),
    ]
}

#[test]
fn packages_can_have_c_code() {
    let world = World::new();
    world.write("one", &parts(&in_c("one", "[c]", "#define VALUE 1")));
    world.write("two", &parts(&in_c("two", "[c]", "#define VALUE 2")));
    world.write("app", &[
        ("dacapo.toml", &app("one = { path = \"../one\" }\ntwo = { path = \"../two\" }")),
        ("main.end", "from one import one\nfrom two import two\ndef main() -> () = print((one(), two()))"),
    ]);
    // Both have a module `raw`.
    world.prints("app", "(1, 2)\n");

    // More files, and all that is known about them. Each change is seen.
    let manifest = "[c]\nsources = [\"c/more.c\"]\ninclude = [\"c\"]\ndefine = { TIMES = \"10\" }\n";
    let system = "[c.linux]\ndefine = { EXTRA = \"1\" }\nlink = [\"m\"]\n[c.macos]\ndefine = { EXTRA = \"1\" }\n[c.windows]\ndefine = { EXTRA = \"1\" }\n";
    let value = "#include \"more.h\"\n#define VALUE more(TIMES) + EXTRA";
    world.write("one", &parts(&in_c("one", &format!("{}{}", manifest, system), value)));
    world.write("one", &[
        ("c/more.h", "#define BASE 7\nint more(int times);\n"),
        ("c/more.c", "#include \"more.h\"\nint more(int times) { return BASE * times; }\n"),
    ]);
    world.prints("app", "(71, 2)\n");
    world.write("one", &[("c/more.h", "#define BASE 8\nint more(int times);\n")]);
    world.prints("app", "(81, 2)\n");
    world.write("one", &[("c/more.c", "#include \"more.h\"\nint more(int times) { return -BASE * times; }\n")]);
    world.prints("app", "(-79, 2)\n");
    world.write("one", &parts(&in_c("one", &format!("{}{}", manifest.replace("10", "100"), system), value)));
    world.prints("app", "(-799, 2)\n");
    assert_eq!(world.compiler("app", &["run", "--no-cache"]), (0, "(-799, 2)\n".to_string()));

    let (code, printed) = world.compiler("app", &["add", "../two"]);
    assert!(code == 0 && printed.contains("It contains C code"), "{}", printed);
}

#[test]
fn mistakes_in_c_code_are_found() {
    let world = World::new();
    let build = |text: &str| {
        world.write("one", &[("main.end", "def length(text: String) -> i32 = c\ndef main() -> () = print(length(\"abc\"))"), ("main.c", text)]);
        world.compiler("one", &["run", "--error-format=short", "."])
    };
    let start = "#include \"main.end.h\"\n#include <string.h>\n";
    let (code, printed) = build(&format!("{}int32_t main_length(const end_text *text) {{ return (int32_t)strlen(end_c_text(text)); }}\n", start));
    assert_eq!((code, &printed[..]), (0, "3\n"));
    for (function, message) in [
        ("int32_t main_length(const end_text *text) { return strlen(end_c_text(text)); }", "main.c:3:52: error: implicit conversion loses integer precision"),
        ("int32_t main_length(const end_text *text) { return (int32_t)strlen(text); }", "main.c:3:68: error: incompatible pointer types"),
        ("int64_t main_length(const end_text *text) { return 1; }", "error: conflicting types for 'main_length'"),
        ("int32_t main_length(const end_text *text) { }", "does not return a value"),
        ("", "main.c does not have the function `int32_t main_length(const end_text *text)`, which is `= c` in main.end"),
    ] {
        let (code, printed) = build(&format!("{}{}\n", start, function));
        assert!(code == 1 && printed.contains(message), "expected: {}\nfound: {}", message, printed);
    }

    world.write("three", &parts(&in_c("three", "[c]\npkg-config = [\"no-such-library\"]", "#define VALUE 1")));
    world.write("three", &[("main.end", "def main() -> () = ()")]);
    let (code, printed) = world.compiler("three", &["run"]);
    assert!(code == 1 && printed.contains("`no-such-library`"), "{}", printed);

    // C code has to be mentioned by a package.
    world.write("two", &parts(&in_c("two", "", "#define VALUE 1")));
    world.fails("two", "A package also needs a `[c]` in its `dacapo.toml`");
    for (line, message) in [
        ("sources = [\"../x.c\"]", "dacapo.toml:3:12: error: `../x.c` is not inside of the package"),
        ("sources = [\"/etc/passwd\"]", "is not inside of the package"),
        ("sources = [\"y.c\"]", "there is no file `y.c`"),
        ("sources = [\"raw.end\"]", "is not a C file"),
        ("sources = \"raw.c\"", "`sources` should be a list of texts"),
        ("include = [\"raw.c\"]", "there is no directory `raw.c`"),
        ("link = [\"-Wl,x\"]", "is not the name of a library"),
        ("pkg-config = [\"--version\"]", "is not the name of a library"),
        ("flags = [\"-O3\"]", "unknown key `flags`. There are `sources`"),
        ("[c.linus]", "unknown key `linus`. Did you mean `linux`?"),
        ("define = { A = 1 }", "`define` should be a table with texts"),
        ("define = { \"A B\" = \"1\" }", "`A B` cannot be a name in C"),
    ] {
        world.write("two", &[("dacapo.toml", &format!("name = \"two\"\n[c]\n{}", line))]);
        world.fails("two", message);
    }
}

/// Run something in a directory of the world, such as `tar`.
fn tool(directory: &Path, program: &str, arguments: &[&str]) -> bool {
    let output = Command::new(program).args(arguments).current_dir(directory).output();
    output.map_or(false, |output| output.status.success())
}

#[test]
fn c_code_can_be_downloaded() {
    let world = World::new();
    world.write("more", &[
        ("more-1.0/more.c", "#include \"more.h\"\nint more(void) { return MORE; }\n"),
        ("more-1.0/more.h", "#define MORE 5\nint more(void);\n"),
        ("more-1.0/inner/inner.h", "#define INNER 2\n"),
    ]);
    assert!(tool(&world.path("more"), "tar", &["-czf", "more.tar.gz", "more-1.0"]));
    let url = |file: &str| url_of(&world.path("more").join(file));
    let write = |url: &str, sum: &str| {
        let sum = if sum.is_empty() { String::new() } else { format!("sha256 = \"{}\"\n", sum) };
        let manifest = format!("[c]\nsources = [\"more.c\"]\ninclude = [\"inner\"]\n[c.download]\nurl = {}\n{}", url, sum);
        let value = "#include \"more.h\"\n#include \"inner.h\"\n#define VALUE more() * INNER";
        world.write("one", &parts(&in_c("one", &manifest, value)));
        world.write("one", &[("main.end", "from mod import one\ndef main() -> () = print(one())")]);
    };
    let sum_in = |text: &str| text.split("sha256 = \"").nth(1).unwrap()[..64].to_string();

    // The error says what to write.
    write(&format!("\"{}\"", url("more.tar.gz")), "");
    let (code, printed) = world.compiler("one", &["run"]);
    assert!(code == 1 && printed.contains("needs a checksum"), "{}", printed);
    let sum = sum_in(&printed);
    write(&format!("\"{}\"", url("more.tar.gz")), &sum);
    // Not needed for this
    assert_eq!(world.compiler("one", &["check"]), (0, String::new()));
    assert_eq!(world.compiler("one", &["run"]), (0, format!("10\ndownloading {}\n", url("more.tar.gz"))));
    // Only once, so it does not matter if it is gone.
    fs::rename(world.path("more/more.tar.gz"), world.path("more/other.tar.gz")).unwrap();
    world.prints("one", "10\n");

    // Another cache, and an address that does not work any more
    let again = |url: &str, sum: &str| {
        write(url, sum);
        fs::remove_dir_all(world.path("cache")).unwrap();
        world.compiler("one", &["run"])
    };
    let both = format!("[\"{}\", \"{}\"]", url("more.tar.gz"), url("other.tar.gz"));
    let (code, printed) = again(&both, &sum);
    assert!(code == 0 && printed.contains("10\n"), "{}", printed);
    let (code, printed) = again(&format!("\"{}\"", url("more.tar.gz")), &sum);
    assert!(code == 1 && printed.contains("cannot download"), "{}", printed);

    // Somebody changed it.
    world.write("more", &[("more-1.0/more.h", "#define MORE 6\nint more(void);\n")]);
    assert!(tool(&world.path("more"), "tar", &["-czf", "more.tar.gz", "more-1.0"]));
    let (code, printed) = again(&format!("\"{}\"", url("more.tar.gz")), &sum);
    assert!(code == 1 && printed.contains("is not what it was"), "{}", printed);

    // The package comes first, and nothing else may be missing.
    world.write("one", &[("more.c", "int more(void) { return 100; }\n")]);
    let (code, printed) = again(&format!("\"{}\"", url("other.tar.gz")), &sum);
    assert!(code == 0 && printed.contains("200\n"), "{}", printed);
    fs::remove_file(world.path("one/more.c")).unwrap();
    world.write("more", &[("empty/readme", "nothing")]);
    assert!(tool(&world.path("more"), "tar", &["-czf", "empty.tar.gz", "empty"]));
    let empty = format!("\"{}\"", url("empty.tar.gz"));
    let sum = sum_in(&again(&empty, "").1);
    let (code, printed) = again(&empty, &sum);
    assert!(code == 1 && printed.contains("there is no `more.c` in"), "{}", printed);

    if tool(&world.path("more"), "zip", &["-qr", "more.zip", "more-1.0"]) {
        let zip = format!("\"{}\"", url("more.zip"));
        let sum = sum_in(&again(&zip, "").1);
        let (code, printed) = again(&zip, &sum);
        assert!(code == 0 && printed.contains("12\n"), "{}", printed);
    }

    for (url, sum, message) in [
        ("\"http://example.org/a.zip\"", &sum[..], "`http://example.org/a.zip` should start with `https://`"),
        ("5", &sum, "`url` should be a text"),
        ("\"https://example.org/a.zip\"", "abc", "a `sha256` is a text with 64 digits"),
    ] {
        write(url, sum);
        world.fails("one", message);
    }
}

/// The files in a directory with pages. Every link in them has to lead somewhere, and there is no name twice.
#[track_caller]
fn pages(directory: &Path) -> Vec<(String, String)> {
    let mut pages: Vec<(String, String)> = fs::read_dir(directory)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .map(|path| (path.file_name().unwrap().to_str().unwrap().to_string(), fs::read_to_string(&path).unwrap()))
        .collect();
    pages.sort();
    let values = |text: &str, name: &str| -> Vec<String> {
        let start = format!(" {}=\"", name);
        text.split(&start[..]).skip(1).map(|rest| rest.split('"').next().unwrap().to_string()).collect()
    };
    for (file, text) in &pages {
        let mut ids = values(text, "id");
        let count = ids.len();
        ids.sort();
        ids.dedup();
        assert_eq!(ids.len(), count, "a name is twice in {}", file);
        for link in values(text, "href").into_iter().filter(|link| !link.starts_with("http")) {
            let (to, id) = link.split_once('#').unwrap_or((&link, ""));
            let to = if to.is_empty() { &file[..] } else { to };
            let page = pages.iter().find(|(name, _)| name == to);
            let is_there = page.map_or(false, |(_, text)| id.is_empty() || text.contains(&format!(" id=\"{}\"", id)));
            assert!(is_there, "{} has a link to {}, which is not there", file, link);
        }
    }
    pages
}

#[test]
fn pages_describe_what_others_can_use() {
    let world = World::new();
    world.write("numbers", &[
        ("dacapo.toml", "name = \"numbers\""),
        ("mod.end", "# Twice\nexport def double(n: i32) -> i32 = n * 2\nexport def other() -> i32 = 1"),
    ]);
    world.write("shapes", &[
        ("dacapo.toml", "name = \"shapes\"\n[dependencies]\nnumbers = { path = \"../numbers\" }"),
        ("mod.end", "# All kinds of shapes. `Circle` is one.\nexport from circle import Circle\nexport from numbers import double\n"),
        ("circle.end", "# Round\nexport def type Circle = {private radius: i32}\n# With this size\nexport def Circle.new(radius: i32) -> Circle = {radius}\n\
                        export def internal() -> i32 = 1\n"),
        ("main.end", "def main() -> () = ()"),
        ("tests/all.end", "def test \"nothing\" = ()"),
    ]);
    // For a library, that is what `mod.end` exports, wherever it comes from.
    assert_eq!(world.compiler("shapes", &["doc"]), (0, "wrote target/doc/index.html\n".to_string()));
    let found = pages(&world.path("shapes/target/doc"));
    let [(name, page)] = &found[..] else { panic!("{:?}", found) };
    assert_eq!(name, "index.html");
    for there in ["<h1>shapes</h1>", "<a href=\"#Circle\"><code>Circle</code></a> is one", "<p>Round</p>", "id=\"Circle.new\"", "<p>With this size</p>", "<p>Twice</p>"] {
        assert!(page.contains(there), "{}\n{}", there, page);
    }
    assert!(!page.contains("internal") && !page.contains("other") && !page.contains("radius</a>"), "{}", page);

    // For a program, every module has a page.
    world.write("app", &[
        ("dacapo.toml", "name = \"app\""),
        ("main.end", "# Does <nothing>.\n\nfrom index import Thing\ndef main() -> () = ()"),
        ("index.end", "# A list of things: all of them\n\nexport def type Thing = {n: i32}"),
        ("use/deep.end", "from index import Thing\nexport from index import Thing\nexport def use(thing: Thing) -> i32 = thing.n"),
        ("hidden.end", "def nobody() -> () = ()"),
    ]);
    assert_eq!(world.compiler("app/use", &["doc"]), (0, "wrote ../target/doc/index.html\n".to_string()));
    let directory = world.path("app/target/doc");
    let found = pages(&directory);
    assert_eq!(found.iter().map(|(name, _)| &name[..]).collect::<Vec<_>>(), ["index-.html", "index.html", "use.deep.html"]);
    assert!(found[1].1.contains("<p>Does &lt;nothing&gt;.</p>") && found[1].1.contains("A list of things: all of them"), "{}", found[1].1);
    assert!(found[2].1.contains("(thing: <a href=\"index-.html#Thing\">Thing</a>)"), "{}", found[2].1);

    // Old pages go away, but nothing else does.
    fs::remove_file(world.path("app/use/deep.end")).unwrap();
    fs::write(directory.join("own.html"), "mine").unwrap();
    assert_eq!(world.compiler("app", &["doc"]).0, 0);
    assert!(!directory.join("use.deep.html").exists());
    assert_eq!(fs::read_to_string(directory.join("own.html")).unwrap(), "mine");
    world.write("site", &[("index.html", "a page of somebody"), ("index-.html", "<meta name=\"generator\" content=\"dacapo doc\">")]);
    let (code, printed) = world.compiler("app", &["doc", "-o", "../site"]);
    assert!(code == 1 && printed.contains("was not made by `dacapo doc`"), "{}", printed);
    assert_eq!(world.read("site/index.html"), "a page of somebody");
    assert!(world.path("site/index-.html").exists());

    // Mistakes are shown as for `check`, and nothing is written.
    world.write("app", &[("hidden.end", "def nobody() -> i32 = missing")]);
    let (code, printed) = world.compiler("app", &["doc", "--error-format=short", "-o", "new"]);
    assert!(code == 1 && printed.contains("hidden.end:1:23: error"), "{}", printed);
    assert!(!world.path("app/new").exists());
}

#[test]
fn pages_of_the_library_and_examples_have_no_dead_links() {
    let world = World::new();
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    fs::create_dir(world.path("here")).unwrap();
    let (code, printed) = world.compiler("here", &["doc", "--library", "-o", "library"]);
    assert_eq!((code, &printed[..]), (0, "wrote library/index.html\n"));
    let library = pages(&world.path("here/library"));
    let page = |name: &str| &library.iter().find(|(file, _)| file == name).unwrap().1;
    for there in ["id=\"Vec.push\"", "id=\"String.trim\"", "id=\"range\""] {
        assert!(page("library.html").contains(there), "{}", there);
    }
    assert!(page("std.random.html").contains("<a href=\"library.html#Range\">Range</a>"));
    // Handles have nothing to show.
    assert!(page("library.html").contains("<b>without</b> <b>copy</b></pre>"));
    for example in ["module_system", "gtk", "gui", "site", "sqlite", "sales"] {
        let path = examples.join(example);
        let (code, printed) = world.compiler("here", &["doc", path.to_str().unwrap(), "-o", example]);
        assert_eq!(code, 0, "{}", printed);
        assert!(!pages(&world.path("here").join(example)).is_empty());
    }
}
