// SPDX-License-Identifier: MIT OR Apache-2.0
//! Test-only early returns in static, separately named copies of our leaf.
//! Neither the original source nor the normal entry point is modified.
use std::{env, fmt::Write, fs, path::PathBuf};

const SOURCE: &str = "../store/src/commit.s";
const STOPS: &[usize] = &[31, 32, 33, 34, 37, 38, 41, 42, 45, 47, 51, 53, 54];

fn main() {
    println!("cargo:rerun-if-changed={SOURCE}");
    if env::var("CARGO_CFG_TARGET_OS").unwrap() != "macos"
        || env::var("CARGO_CFG_TARGET_ARCH").unwrap() != "aarch64"
    {
        return;
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let source = fs::read_to_string(SOURCE).unwrap();
    let (_, body) = source.split_once("\n_catena_commit:\n").unwrap();
    let mut asm = String::from(".text\n.section __TEXT,__ct_stops,regular,pure_instructions\n");
    let mut externs = String::from("unsafe extern \"C\" {\n");
    let mut table = String::from("const STOPS: &[(usize, Leaf, *const [u8; 236])] = &[\n");
    for &index in STOPS {
        let entry = format!("ct_after_{index}");
        writeln!(
            asm,
            ".p2align 2\n.globl _{entry}_image\n_{entry}_image:\n.globl _{entry}\n_{entry}:"
        )
        .unwrap();
        writeln!(externs, "static {entry}_image: [u8; 236];\nfn {entry}(m:*mut u32,g:u32,i:u32,v:u32,r:u32) -> u32;").unwrap();
        writeln!(table, "({index},{entry}, &raw const {entry}_image),").unwrap();
        let mut pc = 0;
        for line in body.lines() {
            if line.trim().is_empty() || line.starts_with("//") {
                continue;
            }
            let renamed = line.replace('L', &format!("L{index}_"));
            if line.ends_with(':') {
                writeln!(asm, "{renamed}").unwrap();
                continue;
            }
            if pc == index {
                let kind = if matches!(pc, 37 | 41) {
                    "ldr w5,"
                } else {
                    "str "
                };
                assert!(
                    line.trim().starts_with(kind),
                    "unexpected access at {index}"
                );
            }
            let op = if pc == index + 1 {
                if matches!(index, 37 | 41) {
                    "    mov w0, w5"
                } else {
                    "    mov w0, wzr"
                }
            } else if pc == index + 2 {
                "    ret"
            } else {
                &renamed
            };
            writeln!(asm, "{op}").unwrap();
            pc += 1;
        }
        assert_eq!(pc, 59);
    }
    fs::write(out.join("stops.s"), asm).unwrap();
    fs::write(out.join("entries.rs"), format!("{externs}}}\n{table}];\n")).unwrap();
}
