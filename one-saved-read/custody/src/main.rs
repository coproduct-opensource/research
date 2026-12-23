// SPDX-License-Identifier: MIT OR Apache-2.0
//! A bounded conformance test, independent of the Lean runtime.
mod audit;
mod block;
mod controls;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
mod hardware;
mod wire;

use audit::{OPEN, grid};
use block::{Executor, exercise};
use std::{
    env, fs,
    io::{self, Write},
    path::Path,
};

fn run(x: &impl Executor, image: &[u8], path: &Path) -> io::Result<()> {
    let inputs = grid();
    let mut data = vec![];
    let mut probes = 0;
    let mut passed = 0;
    let mut routes = [0; 3];
    let mut claims = 0;
    let mut events = 0;
    let mut held = 0;
    let mut checkpoints = 0;
    let mut counts = [0; 59];
    let mut reads = 0;
    let mut work = 0;
    let mut rounds = 0;
    for (i, &job) in inputs.iter().enumerate() {
        let program = job.approved();
        let d = job
            .decide(&program, job.issued(), OPEN)
            .expect("unexpected denial");
        let r = &d.result;
        let k = r.paid.len();
        probes += k;
        passed += usize::from(r.yes);
        work += 3 + 22 * k;
        rounds += 3 + 6 * k;
        let verdict = exercise(x, job, &d, r.route).unwrap();
        routes[verdict.reply as usize] += 1;
        claims += usize::from(verdict.final_state[6] != 0);
        events += verdict.events.len();
        for e in &verdict.events {
            counts[e.pc] += 1;
            reads += usize::from(!e.write);
        }
        held += verdict
            .cuts
            .iter()
            .filter(|m| m[6] != 0 && m[7] == 0)
            .count();
        checkpoints += wire::append(&mut data, i + 1, job, &program, image, r, &verdict);
    }
    let jobs = inputs.len();
    println!(
        "{jobs} jobs, {passed} successful audits, {probes} probes, {work} work, {rounds} time"
    );
    println!("{routes:?} [refuse, share, copy], {claims} claims");
    println!(
        "{events} nonempty cuts and refusals on retry, {reads} payload reads, {held} unresolved debits"
    );
    for (pc, times) in counts.iter().enumerate().filter(|(_, n)| **n > 0) {
        println!("after instruction {pc} (zero based) {times}");
    }
    println!("{checkpoints} checkpoints, {} bytes", data.len());
    assert_eq!(
        [jobs, passed, probes, work, rounds],
        [1728, 864, 2592, 62208, 20736]
    );
    assert_eq!(routes, [1530, 72, 126]);
    assert_eq!(
        [claims, events, held, checkpoints],
        [198, 1608, 1410, 12840]
    );
    controls::check(x);
    let mut f = fs::File::create_new(path)?;
    f.write_all(&data)?;
    f.flush()
}

fn main() -> io::Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [mode, input, out] = args.as_slice() else {
        return Err(io::Error::other("expected model|native IMAGE NEW_OUTPUT"));
    };
    let image = fs::read(input)?;
    if image.len() != 236 {
        return Err(io::Error::other("expected 59 words"));
    }
    if mode == "model" {
        // Carries the supplied image as inert data for separate CR1
        // verification. This mode makes no machine-code checks or calls.
        return run(&block::Model, &image, Path::new(out));
    }
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    if mode == "native" {
        return run(&hardware::Native::verify(&image), &image, Path::new(out));
    }
    Err(io::Error::other(
        "expected model or native (Apple Silicon only)",
    ))
}
