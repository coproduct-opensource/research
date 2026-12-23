# When can three inputs pay four outputs?

Paint each input. Return those three marks and a fourth, chosen
by majority with ties going to the first input. Every input can affect
the result. Every pair of outputs can be told apart. Renaming the
colours never exposes the extra payment. With only two colours, even
checking every function on the colours misses it.

Three colours suffice in a single view. Start with three different
marks. Merge the last two and leave the first alone. The fourth answer
depends on whether the merge happened before or after the transfer.

## What the test measures

Fix a finite order of views. Each input or output diagram has finitely
many positions at every view, with coherent maps to less informed
views. A marking assigns a colour to each position, respecting those
maps. Write X for the inputs, Y for the outputs and B for the colours.
For each fixed uncoloured step and outcome we audit a total function

    F : Hom(X,B) → Hom(Y,B).

Choose a finite list R of recodings B → B. For every r in R and every
marking d check F(r ∘ d) = r ∘ F(d). A transfer is **responsive** if at
every view each pair of outputs can be marked differently and changing
just one input at that view can affect some output there, for each input.
The two input markings must both be compatible. Other views can change.

[The equivalence](../interaction/MarkCharacter.lean) holds for every R.

1. Returning the inputs unchanged is always responsive. No responsive
   transfer passing R can increase the number of positions at any view.
2. Every transfer passing R, even one failing responsiveness, equals
   d ↦ d ∘ f for one unique map f from Y back to X.

Why should a count force a routing table? Keep [all possible answer
functions](../interaction/MarkEnvelope.lean) as one ledger. Restrict
an answer by restricting its output. Evaluation gives a passing,
responsive transfer to this ledger under the identity assumption.
Every input contributes a distinct answer. If even one other answer
exists the count rises. Thus the ledger consists of exactly the input
reads. Restriction of answers forces restriction of their sources.

[Separate tests](../interaction/MarkSuite.lean) recover separate laws.
Distinguishable outputs mean no copying. Sensitivity to each input
means no loss. Together they preserve the sum for every nonnegative
integer valuation of colours. Dependence only on granted inputs is
equivalent to each source edge being granted. [Along a trace](../interaction/MarkHistory.lean)
the edges compose and the total holds at every prefix. Include spent,
held and in-flight positions. The proof assumes faithful passive
instrumentation and the same branch across experiments. It cannot
certify hidden physical effects, durable writes, availability or
selection of branches by the marks themselves.

## The exact threshold

At each view p there must be three compatible global colours, distinct
at p and identical wherever p is invisible. [This condition](../interaction/MarkThreshold.lean)
allows a sufficient list of recodings. Testing a single colour at a
time suffices. Conversely [a single kind of faulty fourth payment](../interaction/MarkDouble.lean)
detects every missing triple. If no recoding can expose that payment at
some view, no list can work. Individual lists still need their own
sufficiency check. Even arbitrarily many reversible
recodings [always fail](../interaction/MarkSafety.lean) at a calibrated
nonempty order of views.

The [simultaneous minimum](../interaction/MarkPalette.lean) at a view
seeing k levels including itself is 1 + 2k. A blank and two stamps per
visible level attain it. For the lower bound add levels in an order
respecting visibility. Three choices for the new level look the same
at earlier levels. At most one can be an old choice. Two more must be
added.

With all recodings checked and honest returns responsive,
[the largest distinguishable output count](../interaction/MarkPeak.lean)
at a view of width n is exactly

| Condition at this view | Maximum | n = 1, 2, 3, 4, 5 |
| --- | --- | --- |
| The triple exists | n | 1, 2, 3, 4, 5 |
| The triple is missing | 2^(2^(n−1)−1) for n positive | 1, 2, 8, 128, 32768 |

Both give zero at zero. The maximum ranges over all input shapes of
that width. A responsive transfer attains it. Fix the first input.
For each nonempty subset of the others, decide whether to return its
colour or the first input's colour when the subset alone differs.
This takes at most one bit per subset. [If the triple is missing](../interaction/MarkFan.lean),
make all the inputs coincide below the view and at incomparable views.
They can then receive at most two different colours at once. Every
bit table works. The earlier three-to-four example is the smallest
failure. Eight is the actual maximum at three. The first attempt to
state four as that maximum failed in Lean.

## Two views

[There must be](../interaction/MarkTwo.lean) three occupied public
reports and three private marks with the same report. Empty reports
do not count. Five private marks suffice. At that minimum the shape
is 3, 1, 1. [Three operations](../interaction/MarkFew.lean) suffice,
no pair does, and even with all permutations at least two distinct
irreversible operations are necessary. These are three laws over every
marking. Each law can require many calls.

The [same four instructions](../interaction/MarkInstallation.lean)
which build review programs also install the three recodings. With an
observed saving, the same private filter gives both services.
[Calibration and a private filter](../interaction/MarkControls.lean)
already suffice for the format result under the other assumptions.
The stronger mark condition is needed for exact provenance. A public
filter alone can leave a service unable to host mixed formats.

## Trial

The [predictions](PREDICTION.md) followed the initial derivation and
preceded both comparison programs. [Lean](../interaction/MarkTrial.lean)
used equality patterns and [Rust](orbits.rs) closed partial assignments
under the group of permutations. The two programs agreed on
[all 81 tables](grid.txt), including the rejected cases. The first
comparison [is recorded here](first.txt). Replacing the sorting routine
to avoid a choice dependency and later routing the operations through
the instruction compiler left every byte unchanged.

| Check | Observed |
| --- | ---: |
| Compatible recodings, reversible subset | 725, 12 |
| Single outputs respecting all permutations and the report | 81 |
| Single outputs passing all three operations | 3 |
| Three-output rules preserving total count | 531,441 |
| Preserving the entire histogram on every input | 162 |
| Of these, switching origins between inputs | 156 |
| Passing the three operations with output separation | 6 |
| Fixed permutations by direct matching | 6 |
| Ordered pairs defeated by a constant public output | 455,625 |
| Other pairs defeated by an adaptive tie rule | 70,000 |
| Minimal report tables passing the criterion | 60 of 243 |

An [involutive example](../interaction/MarkSwitch.lean) swaps the last
two positions just when all three marks differ. Repeating it restores
the input. It preserves every histogram. It has no fixed origin map.
The comparison with equally informed direct matching is a tie. No
speedup is claimed.

[Follow-up checks](observations.txt) rejected changes to an answer,
pass bit and origin. A separate enumeration of normalized self-dual
Boolean functions matched the maximum through width five. Those counts
beyond three followed the initial trial. The algorithms share authorship,
operator and one Apple Silicon host. The Rust code is outside the proof.

## Replay

Run these in `one-saved-read`. The example prints the failure of
commutation and the codes for the three operations. The replay compares
the two grids and runs the exhaustive Rust checks. The last command
shows the exact bound and its control.

```text
lean --run Replay.lean --example
lean --run Replay.lean --repeat
lean --run tools/Read.lean mark-peak
```

## Prior work

Lawvere's result, recorded as [Corollary 3.9 in Leinster](https://arxiv.org/pdf/1209.3606#page=12),
gives the one-view projection theorem for finite inputs. The binary
count is the familiar count of self-dual functions fixing zero. See
[Kotas on self-duality](https://rml.tcs.uj.edu.pl/rml-38/kotas1.pdf)
and [Behrisch and Vargas-García on centralisers](https://doi.org/10.3390/sym13081471).
The claims here concern the converse from plain counts, the threshold
and capacity at each ordered view, and the optimal tests for the
specified two-view palette. There is no claim of historical priority.
