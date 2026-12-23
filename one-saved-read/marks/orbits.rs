//! Exhaustive, synthetic comparison. The rule generator uses group orbits.
//! Build with rustc --edition=2024 -O. Stdout contains only the comparison rows.
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};

type Mark = u8;
type Op = [Mark; 5];
type Input = [Mark; 3];
type Table = [Mark; 29];

const REPORT: Op = [0, 0, 0, 1, 2];
const KIT: [Op; 3] = [[2, 0, 1, 4, 3], [3, 3, 3, 0, 4], [0, 1, 0, 0, 4]];

fn get(f: &Op, t: Mark) -> Mark {
    f[t as usize]
}
fn act(f: &Op, t: Input) -> Input {
    t.map(|i| get(f, i))
}
fn legal(t: Input) -> bool {
    let [a, b, c] = act(&REPORT, t);
    a == b && b == c
}
fn respects(f: &Op) -> bool {
    (0..5)
        .all(|i| (0..5).all(|j| REPORT[i] != REPORT[j] || get(&REPORT, f[i]) == get(&REPORT, f[j])))
}
fn reversible(f: &Op) -> bool {
    (0..5).all(|i| f.contains(&i))
}

fn tuples<const N: usize>(n: Mark) -> impl Iterator<Item = [Mark; N]> {
    (0..usize::from(n).pow(N as u32)).map(move |k| {
        std::array::from_fn(|i| {
            (k / usize::from(n).pow((N - 1 - i) as u32) % usize::from(n)) as Mark
        })
    })
}

// Extend a partial table at its first free row. Close a new entry
// under the entire group, rejecting inconsistent stabilizers.
fn enumerate(inputs: &[Input], perms: &[Op], mut rows: Table, out: &mut BTreeSet<Table>) {
    let Some(i) = rows.iter().position(|&t| t == 5) else {
        assert!(out.insert(rows));
        return;
    };
    let saved = rows;
    'candidate: for answer in 0..5 {
        if get(&REPORT, answer) != get(&REPORT, inputs[i][0]) {
            continue;
        }
        rows = saved;
        for p in perms {
            let j = inputs.binary_search(&act(p, inputs[i])).unwrap();
            let z = get(p, answer);
            if rows[j] != 5 && rows[j] != z {
                continue 'candidate;
            }
            rows[j] = z;
        }
        enumerate(inputs, perms, rows, out);
    }
}

fn commutes(inputs: &[Input], f: &Table, op: &Op) -> bool {
    inputs.iter().enumerate().all(|(i, &t)| {
        let j = inputs.binary_search(&act(op, t)).unwrap();
        get(op, f[i]) == f[j] && get(&REPORT, f[j]) == get(&REPORT, act(op, t)[0])
    })
}

struct Rule {
    table: Table,
    tests: [bool; 3],
    origin: Option<usize>,
}

fn study(inputs: &[Input], perms: &[Op]) -> Vec<Rule> {
    let mut answers = BTreeSet::new();
    enumerate(inputs, perms, [5; 29], &mut answers);
    answers
        .into_iter()
        .map(|table| {
            assert!(perms.iter().all(|op| commutes(inputs, &table, op)));
            let tests = KIT.map(|op| commutes(inputs, &table, &op));
            let origins: Vec<_> = (0..3)
                .filter(|&p| inputs.iter().enumerate().all(|(i, t)| t[p] == table[i]))
                .collect();
            assert!(origins.len() <= 1);
            let origin = origins.first().copied();
            assert_eq!(tests == [true; 3], origin.is_some());
            Rule {
                table,
                tests,
                origin,
            }
        })
        .collect()
}

fn emit(rules: &[Rule], mut w: impl Write) -> io::Result<()> {
    for r in rules {
        w.write_all(&r.table.map(|b| b + b'0'))?;
        w.write_all(b" ")?;
        w.write_all(&r.tests.map(|t| b'0' + u8::from(t)))?;
        writeln!(
            w,
            " {}",
            r.origin.map_or('-', |i| char::from(b'0' + i as u8))
        )?;
    }
    w.flush()
}

fn bag(mut x: Input) -> Input {
    x.sort_unstable();
    x
}
fn triples(inputs: &[Input], rules: &[Rule]) {
    let mut total = 0;
    let mut histogram = 0;
    let mut permutations = 0;
    let mut passed = 0;
    // Plain exhaustive matching with the very same input and output tables.
    let mut available = BTreeSet::new();
    for [i, j, k] in tuples::<3>(3) {
        if i != j && i != k && j != k {
            available.insert(
                [i, j, k].map(|p| std::array::from_fn::<Mark, 29, _>(|r| inputs[r][p as usize])),
            );
        }
    }
    let mut varying = 0;
    for a in rules {
        for b in rules {
            for c in rules {
                let fs = [a, b, c];
                total += 1;
                let balances = inputs
                    .iter()
                    .enumerate()
                    .all(|(i, &t)| bag(t) == bag(fs.map(|r| r.table[i])));
                let fixed = available.contains(&fs.map(|r| r.table));
                let separates = a.table != b.table && b.table != c.table && c.table != a.table;
                let passes = separates && fs.iter().all(|r| r.tests == [true; 3]);
                if fixed {
                    assert!(balances);
                }
                assert_eq!(fixed, passes);
                histogram += usize::from(balances);
                permutations += usize::from(fixed);
                passed += usize::from(passes);
                varying += usize::from(balances && !fixed);
            }
        }
    }
    eprintln!(
        "triples {total} histogram {histogram} varying {varying} fixed {permutations} kit+separation {passed}"
    );
    assert_eq!(
        (total, histogram, varying, permutations, passed),
        (531441, 162, 156, 6, 6)
    );
}

fn majority([x, y, z]: Input) -> Mark {
    if y == z { y } else { x }
}

fn extra(inputs: &[Input], perms: &[Op]) {
    let fourth = std::array::from_fn(|r| majority(inputs[r]));
    let append = |t: Input| [t[0], t[1], t[2], majority(t)];
    for r in perms {
        assert!(commutes(inputs, &fourth, r));
    }
    for i in 0..4 {
        for j in 0..i {
            assert!(inputs.iter().any(|&t| append(t)[i] != append(t)[j]));
        }
    }
    for i in 0..3 {
        let mut t = [0; 3];
        t[i] = 1;
        assert!(legal(t) && append(t) != append([0; 3]));
    }
    let bits = KIT.map(|r| u8::from(commutes(inputs, &fourth, &r)));
    eprintln!(
        "append 3->4 responsive true permutations {} kit {bits:?}",
        perms.len()
    );
    assert_ne!(bits, [1; 3]);
    let mut survivors = 0;
    let binary: Vec<_> = tuples::<3>(2).collect();
    for f in tuples::<8>(2) {
        let ok = tuples::<2>(2).all(|r| {
            binary.iter().enumerate().all(|(i, t)| {
                let j = binary.binary_search(&t.map(|x| r[x as usize])).unwrap();
                f[j] == r[f[i] as usize]
            })
        });
        if ok {
            survivors += 1;
        }
        if f == std::array::from_fn(|i| majority(binary[i])) {
            assert!(ok);
        }
    }
    eprintln!("two colours 256 rules {survivors} survivors including majority");
    assert_eq!(survivors, 8);
}

fn moved(r: &Op) -> bool {
    get(&REPORT, r[0]) != 0
}
fn pairs(inputs: &[Input], ops: &[Op]) {
    let mut both = 0;
    let mut biased = 0;
    for s in ops {
        for t in ops {
            if !moved(s) && !moved(t) {
                // A public-only output marked 0 is fixed by both maps.
                assert!(
                    s.iter()
                        .take(3)
                        .chain(&t[..3])
                        .all(|&z| get(&REPORT, z) == 0)
                );
                both += 1;
                continue;
            }
            let r = if moved(s) { t } else { s };
            let f = std::array::from_fn(|i| {
                let [x, y, z] = inputs[i];
                if x != z && get(r, y) == get(r, z) {
                    y
                } else {
                    x
                }
            });
            assert!(commutes(inputs, &f, s) && commutes(inputs, &f, t));
            for j in 0..3 {
                assert!(inputs.iter().enumerate().any(|(i, t)| f[i] != t[j]));
            }
            biased += 1;
        }
    }
    eprintln!(
        "ordered pairs {} constant report {both} biased {biased}",
        both + biased
    );
    assert_eq!((both, biased), (455625, 70000));
}

fn palettes() {
    let mut all = 0;
    let mut rich = 0;
    for m in 0..=5 {
        for n in 1_usize..=3 {
            for mut k in 0..n.pow(m) {
                all += 1;
                let mut xs = BTreeMap::new();
                for _ in 0..m {
                    *xs.entry(k % n).or_insert(0) += 1;
                    k /= n;
                }
                if xs.len() >= 3 && xs.values().any(|&v| v >= 3) {
                    assert_eq!((m, n), (5, 3));
                    let mut shape = xs.into_values().collect::<Vec<_>>();
                    shape.sort_unstable();
                    assert_eq!(shape, [1, 1, 3]);
                    rich += 1;
                }
            }
        }
    }
    eprintln!("report tables {all} smaller 0 optimal {rich}/243");
    assert_eq!(rich, 60);
}

// Follow-up, after the first grid. Work on functions of bits with
// f(0)=0. Constant unary maps force the other endpoint. Complement
// forces the upper half of each table from the lower half.
fn binary_counts() {
    let mut counts = Vec::new();
    for n in 1..=5 {
        let half = 1_u32 << (n - 1);
        let mask = 2 * half - 1;
        let mut functions = BTreeSet::new();
        for code in 0..(1_u32 << half) {
            if code & 1 != 0 {
                continue;
            }
            let value = |x: u32| {
                if x < half {
                    (code >> x) & 1
                } else {
                    1 - ((code >> (mask ^ x)) & 1)
                }
            };
            let mut table = 0_u32;
            for x in 0..=mask {
                let y = value(x);
                table |= y << x;
                assert_eq!(
                    [value(0), value(x), value(mask ^ x), value(mask)],
                    [0, y, y ^ 1, 1]
                );
            }
            assert!(functions.insert(table));
        }
        counts.push(functions.len());
    }
    eprintln!("binary widths 1..5 {counts:?}");
    assert_eq!(counts, [1, 2, 8, 128, 32768]);
}

fn compare(original: &[u8], candidate: &[u8]) -> io::Result<()> {
    if candidate != original {
        return Err(io::Error::other("different answer, decision or origin"));
    }
    Ok(())
}

fn check_grid(original: &[u8], path: std::ffi::OsString) -> io::Result<()> {
    let mut grid = std::fs::read(path)?;
    compare(original, &grid)?;
    for index in [0, 30, 34] {
        let b = grid[index];
        grid[index] = if b == b'0' { b'1' } else { b'0' };
        assert!(compare(original, &grid).is_err());
        grid[index] = b;
    }
    eprintln!("81 rows match, 3 alterations rejected");
    Ok(())
}

fn main() -> io::Result<()> {
    let inputs: Vec<_> = tuples::<3>(5).filter(|&t| legal(t)).collect();
    let ops: Vec<_> = tuples::<5>(5).filter(respects).collect();
    let perms: Vec<_> = ops.iter().copied().filter(reversible).collect();
    assert!(KIT.iter().all(|f| ops.contains(f)));
    let rules = study(&inputs, &perms);
    let counts = (
        inputs.len(),
        ops.len(),
        perms.len(),
        rules.len(),
        rules.iter().filter(|r| r.origin.is_some()).count(),
    );
    eprintln!("inputs recodings permutations rules origins {counts:?}");
    assert_eq!(counts, (29, 725, 12, 81, 3));
    let mut grid = Vec::new();
    emit(&rules, &mut grid)?;
    match std::env::args_os().skip(1).collect::<Vec<_>>().as_slice() {
        [] => io::stdout().lock().write_all(&grid)?,
        [path] => check_grid(&grid, path.clone())?,
        _ => return Err(io::Error::other("expected at most one path to a Lean grid")),
    }
    triples(&inputs, &rules);
    extra(&inputs, &perms);
    pairs(&inputs, &ops);
    palettes();
    binary_counts();
    Ok(())
}
