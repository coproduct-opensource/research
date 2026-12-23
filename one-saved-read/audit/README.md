# Paid audits

The [ordered plan theorem](../interaction/ReviewReduction.lean) gives a compiler
and a limit on what a reviewer can avoid learning. The [forecast](PREDICTION.md)
fixed the comparisons after development of the theorem and before
writing the runners. The authors, Apple M5 Pro and operator are shared.
The first run used Lean 4.37.1 and Rust 1.96.1. The paper uses five
repeats with the same Lean and Rust 1.100.1.

## Decisions

[Lean](../interaction/ReviewWire.lean) fills one class at a time and
walks the resulting decision trees on the [five-desk service](../federation/README.md).
[Rust](ordinary.rs) cuts permutations into words. It evaluates the
four routes directly for the fixed two histories. The trial uses
different tariffs by slot. Both produced the same [568,301 bytes](result.sha256).
A second run verified them against the recorded digest. Each file
contains every decision for every plan of one through six slots.

| Slots | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Distinct plans | 1 | 3 | 13 | 73 | 501 | 4,051 |

The checker rejected changes to a handle, length, probe, answer,
work, rounds, missing plan and duplicate plan. The first [process
times](observations.txt) were 8.38 s to emit from Lean with prebuilt
proof modules, 0.26 s to compile the Rust comparator and 0.06 s
to emit from Rust. These single process launches include startup.
The interpreted search lost. Enumeration is expensive. The
balanced case below can be built directly.

## Scale

Each row uses the same 4,096 positions. Each service returns a
precomputed bit. All requests pass. Both optimized Rust strategies
receive the same handle and use the same grant. One follows the
compiled links, the other scans a contiguous interval.

| Handles | Probes | Work | Serial rounds | Scan, µs | Links, µs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 16,777,216 | 369,127,424 | 100,691,968 | 3,723.584 | 7,507.750 |
| 4 | 4,194,304 | 92,303,360 | 25,194,496 | 964.833 | 1,897.500 |
| 16 | 1,048,576 | 23,097,344 | 6,320,128 | 277.125 | 505.000 |
| 64 | 262,144 | 5,795,840 | 1,601,536 | 65.875 | 358.875 |
| 4,096 | 4,096 | 118,784 | 53,248 | 6.167 | 11.291 |

Each time is the median of [five run medians](stable). Each run uses
11 samples per case, alternating which strategy runs first. Times
include construction, issuance, validation, reads and receipts. The
clock stops before the batch check. The trials check every first
failure outside the timing window. The interval scan won all 95
comparisons of run medians. The median ratio of links to scan was 2.00.
Both strategies disclosed the same information at the same logical cost.
[Table 1](../paper.pdf#page=7) is computed from the [raw samples](stable)
by [this script](../paper/measurements.py). The [first run](scale.csv)
is kept separately.

The improvement down the table is bought by disclosing the position
more precisely. The last row identifies it. The first row hides it
on success. The bit service, direct index setup and synthetic
in-memory calls limit any prediction about a deployed system.
Concurrent build work on this host can affect elapsed times.

## Check

From `one-saved-read`, compare the emitted files, check all eight
changes and record fresh elapsed samples.

```text
lean --run Replay.lean --repeat
lean --run Replay.lean --timing
```

The second command requires the same cases, probes, work and rounds.
It writes `build/scale.csv`. Elapsed times can vary. The
[recorded environment](stable/environment.txt) names an earlier
version of the launcher. The measured Rust source still has the
recorded digest. For a direct run use

```text
mkdir -p build
rustc --edition=2024 -Dwarnings -O audit/ordinary.rs -o build/ordinary
build/ordinary write build/audit.bin
build/ordinary check build/audit.bin
build/ordinary scale
```
