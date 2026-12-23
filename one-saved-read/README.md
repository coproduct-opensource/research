# One saved read

**Finite audits, two views and the cost of proving origin**

Brandon Crisp, Coproduct Research · December 2026

[Paper](paper.pdf) · [Proof guide](claims/README.md) · [107 claims and controls](claims/claims.tsv) · [Example output](claims/example.txt)

An auditor must find a possible fault in one of **n** slots. The
issuer can give it one of **k** handles. How many paid yes-or-no
questions must it be allowed to ask? In this model a cap **b** works
exactly when **n ≤ k b**. A compiler finds the best tradeoffs among
work, delay and what three observers learn.

One success with fewer than **n** reads proves that some slots are
distinguishable. Keep the verdict privately. With four local edits,
precise observation and a filter for one saved value, that distinction
forces the pure service to support every finite two-view format.
[Theorem 6](paper.pdf#page=12) states the assumptions that force an
elementary topos. [Page 15](paper.pdf#page=15) shows what breaks
when an assumption is removed.

## Try the symmetry test

[Start with three marks](paper.pdf#page=26). Swap the last two only
when all three differ. Every histogram survives, as does every
renaming. Now merge `c` into `a`.

```text
abc → merge  → aba → switch → aba
abc → switch → acb → merge  → aab
```

A fixed routing of inputs would give the same answer both ways. We
prove when a count test across **all** responsive transfers forces
unique origins. At the smallest two-view palette, three recodings
suffice and no pair works. [The exact bound](marks/README.md) also
explains how three inputs can support eight distinguishable outputs
under weaker observation. Marks must be passive and the outcome
under test must stay fixed.

## Replay

Use the full [Lean 4.37.1 release](lean-toolchain) including its
checker binaries, [Rust 1.100.1](rust-toolchain.toml) with Cargo, a
host linker and `shasum`. With those tools installed, replay works
offline. The Lean proofs import only local modules and `Init`. There
are no package downloads. From a checkout of this repository run

```text
cd one-saved-read
lean --run Replay.lean --example
lean --run Replay.lean --controls
lean --run Replay.lean --repeat
lean --run tools/Read.lean mark-peak
lean --run tools/Read.lean scope-main --deps
```

The example prints the program, paid calls, route choices, refusals
and recodings. The controls challenge the proof audit and cache.
The repeat compares two cold builds byte for byte, including the
Rust comparisons. On Apple Silicon macOS it runs the linked ARM64
routine. Use `--repeat --native` to require that machine. Other hosts
run the models if the pinned tools are available.

| To check | Command from this directory |
| --- | --- |
| One cold run | `lean --run Replay.lean` |
| Proofs, checks and Lean experiments without Rust | `lean --run Replay.lean --lean` |
| One theorem and its control | `lean --run tools/Read.lean any-tests` after replay |
| New local timing samples | `lean --run Replay.lean --timing` |
| Iteration using trusted local objects | `lean --run Replay.lean --dev` |
| All source bytes and paths | `lean --run Replay.lean --inventory \| cmp SHA256SUMS -` |
| Rebuild the PDF | [Paper instructions](paper/README.md) |

Cold runs check the [inventory](SHA256SUMS) before and after replay.
Keep generated files under `build/`. The [guide](claims/README.md)
explains the reports, trust boundary, paired controls and six checker
commands. All 1,145 indexed theorems pass without `Classical.choice`.

## What ran

| Experiment | Comparison |
| --- | --- |
| [Paid audit](audit/README.md) | Two searches agreed on 4,642 plans. The interval scan won all 95 timing comparisons at equal disclosure. |
| [Five authorities](federation/README.md) | Two solvers agreed on 1,024 installations across 1,920 cases. No least repair exists. |
| [Program to receipt](custody/README.md) | Source, lowered model, Rust and one Apple Silicon run agreed on 12,840 checkpoints. |
| [Provenance](marks/README.md) | Of 162 histogram-preserving rules, 156 switch origin. All 525,625 pairs of recodings failed. |

This is a standalone result from Catena. The models are finite.
The native check covers one routine with exclusive access to synthetic
memory. The experiments share authorship, operator and machine.
The proof covers the stated models. Independent replication, durable
recovery and general operating system enforcement remain open.

Original work © 2026 Coproduct. Choose [MIT](LICENSE-MIT) or
[Apache-2.0](LICENSE-APACHE). The [fonts](paper/README.md#fonts)
retain their own licenses.
