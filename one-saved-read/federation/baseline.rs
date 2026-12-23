//! Conventional evaluation of the frozen five-desk contract.
//! No generated tables. The solvers run before any comparison.
//! Use only synthetic group values and inert permissions.
use std::env;
use std::fs::{self, File};
use std::io::Write;
use std::time::Instant;

const WIDTH: usize = 1 << 10;
const ROWS: usize = 1920;
const PREFIX: usize = ROWS * 2;
const HEADER: usize = 21;
const STRIDE: usize = HEADER + ROWS * 5;
const C: usize = 1;
const K: usize = 2;
const Q: usize = 4;
const A: usize = 8;
const H: usize = 16;
const T: usize = 32;
const B: usize = 64;
const U: usize = 128;
const V: usize = 256;
const J: usize = 512;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Row {
    group: [u8; 2],
    approval: [bool; 2],
    prod_home: bool,
    prod_target: bool,
    exception: bool,
    time: u8,
}

impl Row {
    fn home(self) -> bool {
        self.prod_home == self.prod_target
    }

    fn index(self, age: u8) -> usize {
        usize::from(self.time.saturating_sub(age) >= 3)
    }

    fn group_at(self, age: u8) -> u8 {
        self.group[self.index(age)]
    }

    fn approved(self, age: u8) -> bool {
        self.approval[self.index(age)]
    }

    fn standing(self) -> bool {
        self.prod_target && self.exception
    }

    fn ideal(self) -> u8 {
        let regular = self.home() && self.group_at(0) == 2 && self.approved(0);
        7 * u8::from(regular) + 8 * u8::from(self.standing())
    }
}

fn history() -> Vec<Row> {
    let mut rows = Vec::with_capacity(ROWS);
    for before in 0..=2 {
        for after in 0..=before {
            for bits in 0..32 {
                for time in 0..10 {
                    rows.push(Row {
                        group: [before, after],
                        approval: [bits & 16 != 0, bits & 8 != 0],
                        prod_home: bits & 4 != 0,
                        prod_target: bits & 2 != 0,
                        exception: bits & 1 != 0,
                        time,
                    });
                }
            }
        }
    }
    assert_eq!(rows.len(), ROWS);
    rows
}

// Ordinary reachability. A directed arc records a positive timed fact.
// The coarse graph forgets the audience and distinction between writer
// and reader. The exception retains its actual local condition.
fn graph(row: Row) -> u8 {
    let mut next = [0_u16; 12];
    let mut link = |from: usize, to: u8, ok: bool| {
        if ok {
            next[from] |= 1 << to;
        }
    };
    link(0, 1, row.group_at(2) > 0);
    link(1, 2, true);
    link(2, 3, row.group_at(5) > 0);
    link(3, 8, row.approved(1));
    link(0, 4, row.group_at(6) > 0);
    link(4, 9, row.approved(0));
    link(0, 5, row.group_at(3) > 0);
    link(5, 6, true);
    link(6, 10, row.approved(0));
    link(0, 11, row.standing());
    let mut seen = 0_u16;
    let mut todo = 1_u16;
    while todo != 0 {
        let id = todo.trailing_zeros() as usize;
        seen |= 1 << id;
        todo = (todo | next[id]) & !seen;
    }
    (seen >> 8) as u8
}

// The informed solver evaluates the actual timed, scoped permissions.
// It does not use the proposed criterion or the six challenges.
fn rights(row: Row, config: usize) -> u8 {
    let age = |mask: usize, prior: u8| if config & mask == 0 { prior } else { 0 };
    let mut result = u8::from(row.standing()) * 8;
    if config & J != 0 && (!row.home() || row.group_at(0) != 2) {
        return result;
    }
    if row.home()
        && row.approved(age(Q, 1))
        && row.group_at(age(C, 2)) == 2
        && row.group_at(age(K, 5)) == 2
    {
        result |= 1;
    }
    if row.approved(0) {
        if row.home() && row.group_at(age(A, 6)) == 2 {
            result |= 2;
        }
        let min_group = if config & (T | B) == 0 { 1 } else { 2 };
        if (row.home() || config & (U | V) == 0) && row.group_at(age(H, 3)) >= min_group {
            result |= 4;
        }
    }
    result
}

// The certificate records the first closed edge, in traversal order.
fn stops(row: Row, s: usize) -> [u8; 4] {
    let sample = |flag, lag| row.group_at(if s & flag == 0 { lag } else { 0 });
    let header = sample(H, 3);
    let check = s & J == 0 || (row.home() && row.group_at(0) == 2);
    let stop = |gates: &[bool]| gates.iter().position(|x| !x).map_or(0, |i| (i + 1) as u8);
    [
        stop(&[
            row.home(),
            sample(C, 2) == 2,
            sample(K, 5) == 2,
            row.approved(u8::from(s & Q == 0)),
            check,
        ]),
        stop(&[row.home(), sample(A, 6) == 2, row.approved(0), check]),
        stop(&[
            header != 0 && (s & T == 0 || header == 2),
            s & B == 0 || header == 2,
            s & U == 0 || row.home(),
            s & V == 0 || row.home(),
            row.approved(0),
            check,
        ]),
        u8::from(!row.standing()),
    ]
}

fn meanings(s: usize) -> [u8; 14] {
    let mut lost = [0; 14];
    for (i, code) in (0..3).enumerate() {
        let writer = code == 2;
        let cloud_role = ["none", "browse", "edit"][i];
        let at_cloud = cloud_role == "edit";
        let at_cluster = matches!(cloud_role, "edit");
        let app_role = [false, false, true][i];
        let header = if s & T == 0 { code >= 1 } else { writer };
        lost[i] = u8::from(writer != at_cloud);
        lost[3 + i] = u8::from(at_cloud != at_cluster);
        lost[6 + i] = u8::from(writer != app_role);
        lost[9 + i] = u8::from(writer != header);
    }
    for bit in [false, true] {
        let received = ["deny", "write"][usize::from(bit)];
        lost[12 + usize::from(bit)] = u8::from(bit != (received == "write"));
    }
    lost
}

fn minimal(feasible: &[usize]) -> Vec<usize> {
    feasible
        .iter()
        .copied()
        .filter(|&s| {
            !feasible
                .iter()
                .any(|&other| other != s && (other & s) == other)
        })
        .collect()
}

fn bill(s: usize) -> (u8, u8) {
    let wait = [3, 2, 1, 1, 1, 1, 2, 1, 2, 5]
        .into_iter()
        .enumerate()
        .filter_map(|(i, d)| (s & (1 << i) != 0).then_some(d))
        .max()
        .unwrap_or(0);
    (
        2 + 3 * s.count_ones() as u8 + 2 * u8::from(s & J != 0),
        2 + wait,
    )
}

fn write_sheet(path: &str) {
    let file = File::create_new(path).expect("new output path");
    let rows = history();
    let clock = Instant::now();
    let coarse: Vec<u8> = rows.iter().copied().map(graph).collect();
    let graph_time = clock.elapsed();
    let refs: Vec<u8> = rows.iter().copied().map(Row::ideal).collect();
    let start = Instant::now();
    let mut exact = Vec::new();
    let mut coherent = Vec::new();
    let mut decisions = Vec::with_capacity(WIDTH * ROWS);
    for s in 0..WIDTH {
        let mut all = true;
        for (&r, &reference) in rows.iter().zip(&refs) {
            let answer = rights(r, s);
            all &= answer == reference;
            decisions.push(answer);
        }
        if all {
            exact.push(s);
            if meanings(s).iter().all(|x| *x == 0) {
                coherent.push(s);
            }
        }
    }
    let best = minimal(&exact);
    let both = minimal(&coherent);
    let elapsed = start.elapsed();
    println!(
        "graph {} rows {:?}, informed {} rows and minimization {:?}",
        ROWS,
        graph_time,
        decisions.len(),
        elapsed
    );
    println!(
        "exact {}, frontier {:?}, coherent exact {}, frontier {:?}",
        exact.len(),
        best,
        coherent.len(),
        both
    );
    let mut out = Vec::with_capacity(PREFIX + WIDTH * STRIDE);
    for (a, b) in refs.iter().zip(&coarse) {
        out.extend([*a, *b]);
    }
    for (s, page) in decisions.chunks_exact(ROWS).enumerate() {
        let div = meanings(s);
        let (work, rounds) = bill(s);
        out.extend([
            exact.contains(&s) as u8,
            div.iter().all(|x| *x == 0) as u8,
            best.contains(&s) as u8,
            both.contains(&s) as u8,
            work,
            rounds,
            objection(s),
        ]);
        out.extend(div);
        for (&r, &answer) in rows.iter().zip(page) {
            out.push(answer);
            out.extend(stops(r, s));
        }
    }
    assert_eq!(out.len(), PREFIX + WIDTH * STRIDE);
    let mut file = file;
    file.write_all(&out).unwrap();
    file.sync_all().unwrap();
    println!(
        "{} bytes written in {:?} including witnesses",
        out.len(),
        clock.elapsed()
    );
}

fn scenario(old: u8, new: u8, was: bool, now: bool, home: bool) -> Row {
    Row {
        group: [old, new],
        approval: [was, now],
        prod_home: home,
        prod_target: true,
        exception: false,
        time: 3,
    }
}

// This field is reported only after the full conventional decision.
fn objection(s: usize) -> u8 {
    let a = scenario(2, 0, true, true, true);
    let b = scenario(1, 1, true, true, true);
    let c = scenario(2, 2, true, true, false);
    let h = scenario(2, 2, false, true, true);
    [(h, 1), (a, 1), (a, 2), (a, 4), (b, 4), (c, 4)]
        .into_iter()
        .position(|(r, mask)| (rights(r, s) ^ r.ideal()) & mask != 0)
        .map_or(0, |i| (i + 1) as u8)
}
fn predicted(sheet: &[u8], rows: &[Row], forecast: &str) {
    let mut count = 0;
    for line in forecast.lines().filter(|l| l.starts_with('|')) {
        let cols: Vec<_> = line.trim_matches('|').split('|').map(str::trim).collect();
        if cols.len() != 9 || !matches!(cols[1], "P" | "L") {
            continue;
        }
        let pair = |s: &str| -> [u8; 2] {
            let (a, b) = s.split_once('→').unwrap();
            [a.parse().unwrap(), b.parse().unwrap()]
        };
        let g = pair(cols[2]);
        let a = pair(cols[3]).map(|v| v == 1);
        for (j, prod_target) in [true, false].into_iter().enumerate() {
            let mut actual = String::new();
            let mut reference = String::new();
            for time in 0..10 {
                let row = Row {
                    group: g,
                    approval: a,
                    prod_home: cols[1] == "P",
                    prod_target,
                    exception: cols[4] == "1",
                    time,
                };
                let i = rows.iter().position(|r| *r == row).unwrap();
                actual.push_str(&format!("{:X}", sheet[PREFIX + HEADER + 5 * i]));
                reference.push_str(&format!("{:X}", sheet[2 * i]));
                count += 1;
            }
            assert_eq!(
                actual,
                cols[5 + j],
                "{} target production={prod_target}",
                cols[0]
            );
            assert_eq!(
                reference,
                cols[7 + j],
                "{} reference production={prod_target}",
                cols[0]
            );
        }
    }
    assert_eq!(count, 180);
    println!("PASS {count} named predictions and {count} reference masks");
}

// This verifier enforces the specified first closed edge. It
// recomputes decisions from a policy evaluator separate from stops().
fn check_route(branch: usize, answer: u8, proposed: u8, expected: u8) -> bool {
    let active = answer & (1 << branch) != 0;
    answer < 16 && active == (proposed == 0) && proposed == expected
}

fn verify(sheet: &[u8], forecast: &str) {
    assert_eq!(sheet.len(), PREFIX + WIDTH * STRIDE);
    let rows = history();
    predicted(sheet, &rows, forecast);
    let mut plain_diff = 0;
    let mut plain_extra = 0;
    let mut raw_diff = 0;
    let mut changed = 0;
    let mut positives = 0;
    let mut tally = [0; 4];
    let pages = sheet[PREFIX..].chunks_exact(STRIDE);
    let mut good = Vec::new();
    let mut strict = Vec::new();
    for (s, block) in pages.enumerate() {
        let flags = &block[..HEADER];
        assert_eq!(&flags[7..], &meanings(s));
        assert_eq!(flags[1], u8::from(s & T != 0));
        let (work, rounds) = bill(s);
        assert_eq!(&flags[4..7], &[work, rounds, objection(s)]);
        let mut exact = true;
        for (i, (r, p)) in rows.iter().zip(block[HEADER..].chunks_exact(5)).enumerate() {
            let ideal = sheet[2 * i];
            let answer = p[0];
            if s == 0 {
                let coarse = sheet[2 * i + 1];
                assert_eq!(ideal, r.ideal());
                assert_eq!(coarse, graph(*r));
                assert_eq!(coarse & answer, answer);
                plain_diff += usize::from(coarse != answer);
                plain_extra += (coarse ^ answer).count_ones() as usize;
                raw_diff += usize::from(ideal != answer);
            }
            assert_eq!(answer, rights(*r, s), "decision {s} row {i}");
            exact &= answer == ideal;
            let denied = stops(*r, s);
            for (b, &d) in denied.iter().enumerate() {
                let open = answer & (1 << b) != 0;
                assert!(check_route(b, answer, p[b + 1], d));
                positives += usize::from(open);
                let wrong = answer ^ (1 << b);
                assert!(!check_route(b, wrong, p[b + 1], d));
                assert!(!check_route(b, answer, p[b + 1] + 1, d));
                assert!(!check_route(b, wrong, u8::from(open), d));
                changed += 1;
            }
        }
        assert_eq!(flags[0], u8::from(exact));
        assert_eq!(flags[6] == 0, exact);
        if exact {
            good.push(s);
            if flags[1] == 1 {
                strict.push(s);
            }
        }
    }
    let e = minimal(&good);
    let c = minimal(&strict);
    for (s, block) in sheet[PREFIX..].chunks_exact(STRIDE).enumerate() {
        assert_eq!(block[2], u8::from(e.contains(&s)));
        assert_eq!(block[3], u8::from(c.contains(&s)));
        for (i, n) in tally.iter_mut().enumerate() {
            *n += usize::from(block[i]);
        }
    }
    println!(
        "ordinary timed graph differs from base on {plain_diff} rows with {plain_extra} extra routes"
    );
    println!("base differs from reference on {raw_diff} rows");
    println!(
        "exact {}, coherent {}, exact minima {}, coherent exact minima {}",
        tally[0], tally[1], tally[2], tally[3]
    );
    assert_eq!(tally, [283, 512, 9, 5]);
    assert_eq!(changed, 4 * ROWS * WIDTH);
    println!(
        "PASS {positives} paths, {} closed routes, {changed} flips each of answer, witness and both rejected",
        changed - positives
    );
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, path] if cmd == "write" => write_sheet(path),
        [cmd, path, forecast] if cmd == "check" => {
            let sheet = fs::read(path).unwrap();
            let contract = fs::read_to_string(forecast).unwrap();
            verify(&sheet, &contract);
        }
        _ => panic!("use write NEW_FILE or check FILE PREDICTION.md"),
    }
}
