# Five authorities and one write

A subject loses the group that grants a write at tick 3. In the
[forecast](PREDICTION.md), the cloud path closes at 5, the proxy at 6
and the application at 9. Each old grant can be genuine. One subject
never had a valid write, yet all three paths were open at tick 4.

## Finding

The guest report at a desk is the tick and its entire vector of
gate replies. An algorithm can use any function of this report,
allow several possible answers and ignore a failed gate. It has
to answer every time and every possible answer must match the
fresh rule. It has no other mutable state, issuer contact or
side channel. Names in the forecast label histories. The same
subject could have followed either history in a separating pair.

With the ten [specified controls](PREDICTION.md#controls), exact
route decisions are possible **if and only if**

```text
Q and (J or (A and H and (C or K) and (T or B) and (U or V))).
```

[Lean proves the bound](../interaction/BeyondMasks.lean) for every
such local algorithm, at arbitrary ticks and for all histories
without acquisition of a new writer. Each control is a right to
obtain or enforce a specific check. It cannot be replaced by an
unspecified summary. No compiler is trusted to say what is possible.

* Compare an approval that just began with one still pending. The
  cluster needs Q. Compare the withdrawn writer to a live writer,
  the reader to a writer and a foreign writer to a local one. Where
  the tables return the same replies, every possible answer must be
  shared. These pairs force the remaining clauses.
* The conjunction of actual gates [suffices](../interaction/SufficientDesks.lean).
  Tests on [four histories](../interaction/RequiredDesks.lean)
  decide the contract. Two additional histories supply the live
  writer and pending approval in the arbitrary-algorithm proof.
* One wrong interpretation persists at I → H for the reader, unless
  T is present. Even a joint owner can enforce exact access and leave
  that error in place. [Coherence](../interaction/MeaningCheck.lean)
  is a property of each translation. A path can cancel two mistakes.

## Minimal sets

| Contract | Exact installations | Inclusion minima | Logical work | Rounds |
| --- | ---: | ---: | --- | --- |
| Access | 283 | 9 | QJ costs 10, each local alternative 20 | 7 or 4–5 |
| Access and meaning | 146 | 5 | QTJ costs 13, each local alternative 20 | 7 or 4–5 |

The control masks for the first row are 189, 190, 221, 222, 317,
318, 349, 350 and 516. The second keeps 189, 190, 317 and 318
and replaces 516 by 548. [The frontier](../interaction/ControlFront.lean)
contains every inclusion minimum. There is no least installation.
[Work and rounds](../interaction/ControlBoard.lean) cannot increase
when contacts are dropped. The fixed logical charges cover the added
checks, setup and output. They exclude installing the applications,
compiling the policy and the common work of the old gates. A contact
order alone does not compare how much an observer learns.

The cloud and cluster chain has no cycle. At tick 3 even the combined
stale group readings with fresh approval cannot separate a withdrawn
writer and a live one. [One current group bit](../interaction/DeskLimits.lean)
at either end, or the joint answer, resolves that ambiguity.
Conversely each of three desks around a cycle can decide from its
copy of an identical current bit. Cycle membership does not settle
the question. Equal observations must entail equal answers. This
condition is exact for the specified local decisions.

## What the trial checked

Two implementations compared 1,024 installations on 1,920 rows each.
The paired [first outputs](observations.txt) matched in all 9,855,744
bytes. They included 970,752 positive paths and 6,893,568 closed
routes. All 180 named masks and their 180 reference masks matched
the predictions. Changing each route's answer, witness or both was
rejected. The separate file check changes nine fields, including
both frontier flags and the divergence at the reader code.

The timed [graph search](baseline.rs) with labels erased returned
1,024 extra routes in 604 rows. It found the mixed-age paths. The
unrepaired typed policy differed from the current source on 584 rows.
The informed conventional solver matched the Lean decisions. In
the sequential repeat its compiled Rust process wrote the sheet
in about 17 ms by its own timer. Lean took 7.43 s including startup
and interpretation. The Rust verifier took about 10 ms. These are
single-host observations of different execution modes. There is no
claim of a runtime advantage over an informed conventional solver.

## Evidence and replay

The [path checker](../interaction/PathCheck.lean) verifies an open
route or a cut covering every path in a series or parallel network.
The [wire check](../interaction/DecisionSheet.lean) uses zero for
success and a one-based index of a stopped edge for each refusal.
The [time theorem](../interaction/WindowClosure.lean) takes the last
of the first dependent expiries. It is exact at a jointly admissible
schedule. Opposing expiry pairs (4,8) and (8,4) give 4 even though
the marginal calculation gives 8. [The standing grant](../interaction/WithdrawalTime.lean)
keeps the copy right alive after every dependent path has failed.

The [output file](result.sha256) starts with 1,920 pairs of bytes
for the reference and the untyped graph. In ascending mask order
each block starts with 21 bytes. Four flags give exactness, coherence
and membership in each frontier. Then come work, rounds, the first
failed check of six or zero, and the 14 translation differences.
Each decision occupies five bytes, a permission mask followed by
four edge indices in route order. The [emitter](../interaction/DecisionWire.lean)
uses the same lists as the proofs.

Use `lean --run Replay.lean --repeat` from `one-saved-read` to compare
both programs and challenge the checker. For a direct Rust run from
the same directory use

```text
mkdir -p build
rustc --edition=2024 -D warnings -O federation/baseline.rs -o build/baseline
build/baseline write build/federation.bin
build/baseline check build/federation.bin federation/PREDICTION.md
(cd build && shasum -a 256 -c ../federation/result.sha256)
```

The prediction was recorded in our development history at `57441ef`
before either program. This chronology is author-reported.
Both first runs started on 22 December 2026 at 22:33:43 UTC. Their
timing wrappers returned 1 when an optional clock query was denied
after output. The data files and checker output were retained. Both
programs and the verifier succeeded with the timing counters available
on repeat, with the same [digest](result.sha256). Both algorithms
have the same authorship, operator and Apple Silicon host. The
five systems are synthetic, with truthful inputs, one clock and
one atomic source change. No external service was queried. Allowing
writer acquisition breaks sufficiency in this class. No network,
durability or identity mechanism is proved here.
