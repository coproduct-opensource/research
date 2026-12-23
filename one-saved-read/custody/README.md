# From a paid read to a native edit

The [forecast](PREDICTION.md) fixed the grid before the first
combined run. All counts matched. Each of four paths emitted the same
5,293,380 bytes for 12,840 checkpoints in 1,728 jobs.

| Path | What ran |
| --- | --- |
| [Source](../interaction/CustodyFiles.lean) | Guarded review, reference edit and prefixes |
| [Lowering](../interaction/CustodyPlayback.lean) | Ticket compiler, CA1 interpreter and decoded ARM64 in Lean |
| [Rust model](src/block.rs) | Separate policy and effect code, with a supplied image carried as data |
| [Apple Silicon](src/hardware.rs) | The Rust reviewer, a linked [leaf](../store/src/commit.s) and thirteen separate test entries |

## Results

864 reviews passed. The 2,592 probes cost 62,208 work units and
20,736 time units including fixed charges. The final replies were
1,530 refusals, 72 shared edits and 126 private copies.

For each native return we checked the result and all fifteen words.
For each access, a fresh copy of the loan ran through that access.
A [test entry](build.rs) replaces exactly two following instructions
with a move and a return. The normal path has no replacements.
All fourteen entry addresses and byte sequences were checked before
the first call. An input image is never executed.

At each stop we compared the whole block and the value of any payload
read. The 1,608 nonempty prefixes included 210 such reads. Retrying
the original leaf on a separate copy of each projected state refused
a second edit and left every word unchanged. In 1,410 states the
claim existed without a completion seal. That credit stays held.

[Controls](../interaction/CustodyControls.lean) rejected 18 altered
receipts. Separate [checks](src/controls.rs) covered a wrong handle,
revoked read, replaced selector, stale group, independent copy grant
and live veto. See the [stop counts](observations.txt) and
[proof boundary](../paper.pdf#page=20).

## Replay

From `one-saved-read` on Apple Silicon macOS, require two complete
native comparisons and inspect the cut theorem with its control.

```text
lean --run Replay.lean --repeat --native
lean --run tools/Read.lean custody-cuts
```

The reports in `build/native` include the input image, the common
`custody.bin` trace and the Rust logs. On other hosts drop `--native`
to run the models and write `build/model`. The replay requires a
native host for the hardware claim.

The [first](runs/first.txt) and [second](runs/second.txt) runs used
Rust 1.96.1. [Two](runs/stable1.txt) [repeats](runs/stable2.txt)
used 1.100.1. All four used Lean 4.37.1 on one M5 Pro running macOS
27.3. The revision in each log names the forecast. The trial driver
and Rust sources were added after it. The original driver imported
`CustodyControls` and delegated `main` directly to
`Catena.Custody.Trial.cli`. The archived logs include its digest.
Run `shasum -a 256 -c --quiet forecast.sha256 sources.sha256` here to
verify the forecast, trial modules, Rust sources and assembly.

The authors, hardware and operator are shared. Each access record
identifies the planned cut and records values checked at that cut.
The hardware runs use distinct synthetic blocks. No physical break,
power loss or concurrent observer is involved. CR1 binds its fields
to an independently supplied job and marker. It gives no proof of
origin, durable storage or elapsed performance.
