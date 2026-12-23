// SPDX-License-Identifier: MIT OR Apache-2.0
//! Independent permutation-and-cut search and a balanced interval scan.
//! All examples use local synthetic data. No application access is needed.
use std::env;
use std::fs::{self, OpenOptions};
use std::hint::black_box;
use std::io::Write;
use std::time::Instant;

const COUNTS: [usize; 6] = [1, 3, 13, 73, 501, 4051];

// All rows are approved writers on a production target at tick three.
// Cy is foreign. Neither subject has the standing exception.
fn compare(mask: u16, foreign: bool) -> bool {
    assert!(matches!(mask, 190 | 126));
    let local = !foreign;
    let reference = [local, local, local, false];
    let header_needs_home = mask & (128 | 256 | 512) != 0;
    let deployed = [local, local, !header_needs_home || local, false];
    deployed == reference
}

fn record(row: &mut Vec<u8>, word: &[u8], n: u8, position: u8, mask: u16) {
    let mut work = 3;
    let mut time = 3;
    let mut answer = true;
    let offset = row.len();
    row.push(0);
    for &slot in word {
        work += 23 + slot;
        time += 6 + n - slot;
        row.push(slot);
        row[offset] += 1;
        if !compare(mask, slot == position) {
            answer = false;
            break;
        }
    }
    assert_eq!(answer, mask == 190);
    row.resize(offset + 1 + usize::from(n), 255);
    row.extend([u8::from(answer), work, time]);
}

fn cut(order: &[u8], rows: &mut Vec<Vec<u8>>) {
    let n = order.len();
    for mask in 0..(1 << (n - 1)) {
        let mut blocks = Vec::new();
        let mut start = 0;
        for i in 0..n {
            if i + 1 == n || mask & (1 << i) != 0 {
                blocks.push(&order[start..=i]);
                start = i + 1;
            }
        }
        // Keep the unique permutation of blocks ordered by least element.
        if !blocks
            .windows(2)
            .all(|w| w[0].iter().min() < w[1].iter().min())
        {
            continue;
        }
        let mut row = vec![n as u8];
        for p in 0..n as u8 {
            let word = blocks.iter().find(|w| w.contains(&p)).unwrap();
            row.push(word[0]);
            for setting in [190, 126] {
                record(&mut row, word, n as u8, p, setting);
            }
        }
        assert_eq!(row.len(), 1 + n * (2 * n + 9));
        rows.push(row);
    }
}

fn permute(order: &mut [u8], pos: usize, rows: &mut Vec<Vec<u8>>) {
    if pos == order.len() {
        cut(order, rows);
        return;
    }
    for j in pos..order.len() {
        order.swap(pos, j);
        permute(order, pos + 1, rows);
        order.swap(pos, j);
    }
}

fn oracle() -> Vec<u8> {
    let mut output = Vec::new();
    for (index, count) in COUNTS.into_iter().enumerate() {
        let n = index as u8 + 1;
        let mut rows = Vec::new();
        permute(&mut (0..n).collect::<Vec<_>>(), 0, &mut rows);
        rows.sort_unstable();
        assert_eq!(rows.len(), count);
        assert!(rows.windows(2).all(|w| w[0] < w[1]));
        for row in rows {
            output.extend(row);
        }
    }
    assert_eq!(output.len(), 568301);
    output
}

fn check(path: &str) {
    let actual = fs::read(path).unwrap();
    let expected = oracle();
    let accepts = |data: &[u8]| data == expected.as_slice();
    assert!(accepts(&actual), "different plan, trace, verdict or charge");
    // Change the first two-slot row, then delete or duplicate a complete plan.
    let mut changed = actual.clone();
    let start = 12;
    let size = 27;
    for off in [1, 2, 3, 5, 6, 7] {
        changed[start + off] ^= 1;
        assert!(!accepts(&changed));
        changed[start + off] ^= 1;
    }
    changed.drain(start..start + size);
    assert!(!accepts(&changed));
    let duplicate = &actual[start + size..start + 2 * size];
    changed.splice(start..start, duplicate.iter().copied());
    assert!(!accepts(&changed));
    println!("PASS 4642 ordered plans, 568301 bytes, eight changes rejected");
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Receipt {
    calls: usize,
    answer: bool,
    work: usize,
    rounds: usize,
}

fn settle(calls: usize, answer: bool) -> Receipt {
    Receipt {
        calls,
        answer,
        work: 3 + 22 * calls,
        rounds: 3 + 6 * calls,
    }
}

// Each call receives one handle and the read-only comparison service.
// The issuer's private position and earlier requests are out of scope.
#[inline(never)]
fn interval(bits: &[u8], width: usize, handle: usize) -> Receipt {
    assert!(handle.is_multiple_of(width) && handle <= bits.len() - width);
    let block = &bits[handle..handle + width];
    if let Some(i) = block.iter().position(|&v| v != 1) {
        settle(i + 1, false)
    } else {
        settle(width, true)
    }
}

#[derive(Clone, Copy)]
struct Slot {
    head: usize,
    next: Option<usize>,
}

#[inline(never)]
fn linked(bits: &[u8], plan: &[Slot], handle: usize) -> Receipt {
    assert_eq!(plan[handle].head, handle);
    let mut calls = 0;
    let mut slot = Some(handle);
    while let Some(i) = slot {
        calls += 1;
        if bits[i] != 1 {
            return settle(calls, false);
        }
        slot = plan[i].next;
    }
    settle(calls, true)
}

fn balanced(n: usize, width: usize) -> Vec<Slot> {
    (0..n)
        .map(|i| Slot {
            head: i / width * width,
            next: (!(i + 1).is_multiple_of(width)).then_some(i + 1),
        })
        .collect()
}

fn cases() -> Vec<(usize, usize)> {
    let mut pairs = Vec::new();
    for n in [64, 256, 1024, 4096] {
        for k in [1, 4, 16, 64, n] {
            if pairs.last() != Some(&(n, k)) {
                pairs.push((n, k));
            }
        }
    }
    pairs
}

fn failures() {
    for (n, k) in cases() {
        let width = n / k;
        let mut bits = vec![1; n];
        let plan = balanced(n, width);
        for p in 0..n {
            bits[p] = 0;
            let expected = settle(p % width + 1, false);
            assert_eq!(linked(&bits, &plan, plan[p].head), expected);
            assert_eq!(interval(&bits, width, p / width * width), expected);
            bits[p] = 1;
        }
    }
}

fn measure(n: usize, k: usize, compiled: bool) -> u128 {
    let begin = Instant::now();
    let bits = black_box(vec![1; n]);
    let width = n / k;
    let mut completed = Vec::with_capacity(n);
    if compiled {
        let plan = balanced(n, width);
        for p in 0..n {
            let handle = black_box(plan[p].head);
            completed.push(linked(&bits, &plan, handle));
        }
        black_box(&plan);
    } else {
        for p in 0..n {
            let handle = black_box(p / width * width);
            completed.push(interval(&bits, width, handle));
        }
    }
    black_box(&completed);
    let elapsed = begin.elapsed().as_nanos();
    assert!(completed.iter().all(|r| *r == settle(width, true)));
    let add = |f: fn(&Receipt) -> usize| completed.iter().map(f).sum::<usize>();
    assert_eq!(add(|r| r.calls), n * n / k);
    assert_eq!(4 * n + add(|r| r.work), n * (7 + 22 * width));
    assert_eq!(4 * n + add(|r| r.rounds), n * (7 + 6 * width));
    elapsed
}

fn time_grid() {
    failures();
    println!("n,k,variant,probes,work,rounds,median_ns,samples_ns");
    for (n, k) in cases() {
        let mut samples = [Vec::new(), Vec::new()];
        for i in 0..11 {
            for compiled in [i % 2 == 0, i % 2 != 0] {
                samples[usize::from(compiled)].push(measure(n, k, compiled));
            }
        }
        for (variant, series) in ["interval", "links"].into_iter().zip(samples) {
            let mut sorted = series.clone();
            sorted.sort_unstable();
            let values = series
                .iter()
                .map(u128::to_string)
                .collect::<Vec<_>>()
                .join(" ");
            let calls = n * n / k;
            let work = n * 7 + calls * 22;
            let rounds = n * 7 + calls * 6;
            println!(
                "{n},{k},{variant},{calls},{work},{rounds},{},{values}",
                sorted[5]
            );
        }
    }
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, file] if cmd == "write" => {
            let mut f = OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(file)
                .unwrap();
            f.write_all(&oracle()).unwrap();
        }
        [cmd, file] if cmd == "check" => {
            check(file);
            failures();
        }
        [cmd] if cmd == "scale" => time_grid(),
        _ => panic!("expected write NEW_FILE, check FILE or scale"),
    }
}
