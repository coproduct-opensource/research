# Proof guide

[One saved read](../paper.pdf) · [Start the replay](../README.md#replay) · [Claim register](claims.tsv) · [Theorem names](theorems)

Start with `lean --run Replay.lean --repeat` in `one-saved-read`. Then run

```text
lean --run tools/Read.lean any-tests
lean --run tools/Read.lean Catena.Marks.test_character --deps
lean --run tools/Read.lean edit-threshold
lean --run tools/Read.lean scope-main
lean --run tools/Read.lean edit-optimal
```

The first command prints the result, assumptions, limit, Lean type,
source, transitive axioms and a paired control. The next lists the
local dependency closure and its first imports from `Init`. A control
may be a counterexample, a boundary case or a related check. Read
its type. The register links proofs to the paper by hand. Replay
checks the names, types and dependencies. It cannot judge the prose.

## From paper to code

| Result | Scope | Claim keys |
| --- | --- | --- |
| [1 · Ordered search](../paper.pdf#page=4) | One possible failing position, local replies and resumable prefixes. The handle depends only on the position. | `review-reduction`, `review-width` |
| [2 · Frontier](../paper.pdf#page=5) | Positive probe cost and separate per-outcome limits. The same information gives an ordinary solver the same bound. | `review-front`, `review-solver`, `review-scale` |
| [3 · Lifts](../paper.pdf#page=6) | Every Boolean test on the whole private fiber. Surjectivity of each marginal can lose a correlation. | `review-image`, `review-marginals`, `review-clearance` |
| [4 · Five desks](../paper.pdf#page=9) | Fixed translation rules, one source change, one clock and specified incoming views. | `federation-view`, `federation-six`, `federation-controls` |
| [5 · Installation](../paper.pdf#page=11) | Four local edits on fixed named formats. A callable compiler needs callable operations. | `edit-basis`, `edit-construct`, `edit-composition` |
| [6 · Threshold](../paper.pdf#page=12) | Faithful two-view observation, pairs, the edits, retained verdict, one saving and one exact private filter. | `edit-threshold`, `format-task`, `edit-independence`, `scope-main` |
| [7 · Program bytes](../paper.pdf#page=16) | Nonempty admitted programs of at most 255 slots, common tariffs, all live restrictions. | `scope-canonical`, `scope-compose`, `scope-pairs` |
| [8 · Prefixes](../paper.pdf#page=18) | Exact joint observations, exclusive loan and bound inputs. Progress needs retention and a successful continuation. | `custody-all`, `custody-exact`, `scope-exact-proof`, `custody-recovery`, `edit-optimal` |
| [9 · Count forces origins](../paper.pdf#page=21) | All finite diagrams on an ordered set of views, identity calibration, every compatible marking, fixed outcome. | `any-tests`, `maximal-answers` |
| [10 · Testability](../paper.pdf#page=22) | Existence of a sufficient family of recodings. A particular family needs a separate check. | `forms`, `mark-challenge`, `mask-width` |
| [11 · Palette](../paper.pdf#page=23) | Count the levels visible at each view including itself. Permission is a further requirement. | `mark-price`, `mark-readout` |
| [12 · Exact maximum](../paper.pdf#page=24) | Calibrated, all recodings, fixed local width and arbitrary diagram. | `mark-peak` |
| [13 · Three laws](../paper.pdf#page=25) | Five private marks over three reports in groups of sizes 3, 1 and 1. | `mark-kit`, `mark-grid` |
| [14 · Common service](../paper.pdf#page=27) | Callable operations, finite supported terms, passive observation and a fixed unmarked branch. | `mark-review`, `mark-prefix`, `mark-filter` |

In result 12 the maximum at width `n` is `n` with a local triple.
Without it the maximum is zero for zero inputs and `2^(2^(n-1)-1)`
otherwise. The bound applies to every passing transfer with locally
distinguishable outputs. The attaining example also responds to every
input. It need not be realizable on a particular fixed input diagram.

[The combined theorem](../interaction/ScopeFundamental.lean) and
[callable realization](../interaction/TableExecution.lean) have
different premises. Replacing an arbitrary correct reviewer by an
optimal one can change its transcript while meeting the promised
limits. The compiler preserves the selected order's observations.
[Marking](../interaction/MarkInstallation.lean) uses the same
instructions. Neither service authenticates its own observations.

## What the checks cover

[Result](../Result.lean) only imports proofs. Its closure must contain
all [231 modules](modules). [Replay](../Replay.lean) reads the imports
with Lean, builds them in order, calls `leanchecker --fresh` and
runs the [inspector](../tools/Inspect.lean). The inspector rejects
local axioms, open types, unsafe theorem roots and any axiom outside
`propext` and `Quot.sound`, including uses through `Init`. The
[expected reports](reference.sha256) cover the 6,452 local declarations.
Of these, 28 unsafe and 38 partial definitions are compiler helpers.
All 1,145 indexed theorems are safe.

| Transitive axioms of the indexed theorem | Count |
| --- | ---: |
| None | 179 |
| Propositional extensionality only | 209 |
| Quotient soundness only | 6 |
| Both | 751 |

The [checker driver](../tools/Kernels.lean) exports all named roots,
their dependencies and the primitive quotient operations through
`leanexport`. It requires the [recorded hashes](export.sha256).
`leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`,
`con-leche` and `con-ron` each read this same export. Each must also
accept a small valid export and reject the same file after replacing
the proof of `id_eq` by its proposition. A nonzero status alone does
not qualify. On the invalid input Nanoda reports an assertion and
Lean4Lean can print a panic before the type error. On valid inputs
the driver rejects panic diagnostics.

These commands share a producer, operator and some code. They check
proofs relative to the stated foundations. They provide no guarantee
about authorship, omission of an observation, or interpretation of
the model. [The receipt trial](../custody/README.md) is a comparison
on a finite grid. The Rust programs, linker, hardware, durable records,
trusted inputs and timing measurements remain outside the Lean proof.

## Reading the files

The replay writes `build/native`, `build/model` or `build/lean`.
[Read](../tools/Read.lean) picks the first of these with matching
proof report digests. It does not load proof objects. Each report
directory has its own `SHA256SUMS`.

| File | Content |
| --- | --- |
| `index.tsv` | Register with source paths for claim and control |
| `statements.txt` | Pretty-printed theorem types |
| `declarations.tsv` | File, kind, safety, indexed flag, name and transitive axioms |
| `dependencies.tsv` | 102,449 direct references as source name, target module and target name |
| `signatures.tsv` | All elaborated types in the inspector's prefix encoding |
| `definitions.tsv` | 2,844 definition and opaque bodies in the same encoding |
| `proof.ndjson` | Kernel export with proof terms and imported dependencies |
| `checkers.txt` | Results of the six commands |
| `example.txt` | [Expected example](example.txt) including withdrawal and a changed program |

The prefix encoding keeps universe arguments and binder modes, uses
indices for bound variables and ignores local names and metadata.
Inspect the proof terms in `proof.ndjson` or read the Lean sources.
For example, to check all generated bytes after the native run use

```text
(cd build/native && shasum -a 256 -c --quiet SHA256SUMS)
```

The `--dev` option trusts the local cache and skips the full source
inventory. It checks object digests and rebuilds affected callers.
Use cold replay for a result. `--controls` uses a separate disposable
project to test damaged files, missing and cyclic imports, changes to
a dependency, a bad object, wrong platform, added axiom, proof hole,
choice, changed root and absent theorem. These tests exercise the
tools. They are separate from the mathematical counterexamples.
