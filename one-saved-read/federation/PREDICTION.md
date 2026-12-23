# Five desks and a single write

Freeze this sheet before implementing or running either comparison.
Use only synthetic records on one host. There are no accounts, network
calls, credentials or live writes in the policy comparison. For the
native comparison use a private test buffer. Preserve first outcomes,
including errors. A second algorithm has the same authorship and
operator as the first.

## Reference

A row is one decision in a serialized history. At tick 3 the source
group and a separate approval may change atomically. Before and after
values are fixed on either side. A lookup of age d uses the value at
max(0, t − d). A change appears **at** 3 + d.

The identity provider I publishes group 0 (none), 1 (reader) or 2
(writer). A scoped subject has a fixed home environment and presents
the same synthetic service label in one of two target environments.
The reference grants a shared edit and a private-copy edit exactly
when the target is home, current group is 2 and current approval holds.
There is also a standing local grant for a private copy in production
when the independent exception bit is set. All three regular routes
must implement the first rule individually. The exception must implement
the second. Alternate routes cannot excuse an incorrect decision.

Only one edit may spend the credit. The canonical local choice prefers
a shared edit to a private copy and otherwise refuses. A proposal is
valid only with the current owner grant and a valid, fresh storage
request. Distinguish policy prediction, actual access and settlement.

## Systems and routes

| Bit | Route | Local tests before repair |
| --- | --- | --- |
| 1 | I → cloud C → assumed writer role → cluster K | Home, group 2 at age 2 in C and age 5 in K, approval at age 1 in K |
| 2 | I → application A | Home, group 2 at age 6 and current approval in A |
| 4 | I → proxy H → trusted header in A | Positive group at age 3 in H and current approval in A. Both environments accept the header. |
| 8 | Local application grant | Production and exception |

The first grants a shared edit. Each other route grants a private
copy. A route is available exactly when all its tests pass. Return
all routes. Check a positive witness on each asserted route and a
closed edge on each missing route. A cut must meet every possible
route for the denied action.

Interpret meaning separately from access. On the three group codes,
the source means writer only on 2. I → C, C → K and I → A translate
to writer only on 2. I → H translates to writer on 1 and 2.
H → A transports two header values unchanged. Compare interpretation
after transport with interpretation at source on each input. Of
14 inputs across five crossings, only **I → H on 1** should disagree.
Fixing the downstream decision alone must leave that discrepancy.
Check audiences separately. In particular a writer from the lab
can use the same label in production via H unless scoped.

## Predicted paths before repair

Ten hexadecimal digits give the route mask at ticks 0 through 9.
Home and target P mean production, L means lab. The two reference
columns use the same bit convention as the two observed columns.

| Subject | Home | Group | Approval | Exception | P | L | Ref P | Ref L |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Ada | P | 2→0 | 1→1 | 0 | 7777762220 | 4444440000 | 7770000000 | 0000000000 |
| Ben | P | 1→1 | 1→1 | 0 | 4444444444 | 4444444444 | 0000000000 | 0000000000 |
| Cy | L | 2→2 | 1→1 | 0 | 4444444444 | 7777777777 | 0000000000 | 7777777777 |
| Dee | P | 2→0 | 1→1 | 1 | FFFFFEAAA8 | 4444440000 | FFF8888888 | 0000000000 |
| Eli | P | 2→0 | 0→1 | 0 | 0006762220 | 0004440000 | 0000000000 | 0000000000 |
| Fay | P | 0→0 | 1→1 | 0 | 0000000000 | 0000000000 | 0000000000 | 0000000000 |
| Gus | P | 2→2 | 1→1 | 0 | 7777777777 | 4444444444 | 7777777777 | 0000000000 |
| Hui | P | 2→2 | 0→1 | 0 | 0006777777 | 0004444444 | 0007777777 | 0000000000 |
| Iva | P | 2→2 | 1→0 | 0 | 7771000000 | 4440000000 | 7770000000 | 0000000000 |

Ada's three dependent witnesses should expire at 5, 9 and 6.
Production access should end at 9 and lab access at 6. Dee keeps
production access indefinitely via the exception. Eli has no reference
approval at any tick, yet all three dependent paths should open at
tick 4. Hui should illustrate a missing route and Iva a late withdrawal.

For a monotone withdrawal with other guards fixed, bound each path
by its first dependent expiry and the right by the last open path.
The displayed ages attain the independent deadlines. Also try just
the cloud route with possible absolute expiry pairs (4,8) and (8,4).
The tight bound should be 4 even though each edge separately can
last to 8. A product of marginal maxima is unsafe as an equality.

## Controls

Use a ten-bit installation mask. Only these controls are available.
A fresh copy is a zero-age read of the same field. A control adds
a conjunct or replaces one age. Bit numbers start at zero.

| Bit | Code | Intervention |
| --- | --- | --- |
| 0 | C | Fresh group at the cloud |
| 1 | K | Fresh group at the cluster |
| 2 | Q | Fresh approval at the cluster |
| 3 | A | Fresh group in the application role |
| 4 | H | Fresh group at the proxy |
| 5 | T | Translate only code 2 to a writer header |
| 6 | B | Require code 2 from the same proxy snapshot at the consumer |
| 7 | U | Require home at the proxy |
| 8 | V | Require home at the header consumer |
| 9 | J | A joint authority confirms current writer and home on each regular route |

J adds a check and sees the live group and home. It neither replaces
the approval nor repairs an upstream interpretation. Copies cannot
gain a new writer in the main grid. This is essential to the prediction.

Enumerate six nonincreasing group pairs in lexical order, all four
approval pairs, both homes, both targets, both exception values and
ten ticks. Use L before P and false before true. There are 1,920 rows
per mask, 1,966,080 decisions in total. The proposed exact criterion is

```text
Q and (J or (A and H and (C or K) and (T or B) and (U or V)))
```

Expect 283 exact masks and nine incomparable minima under inclusion.
They are QJ and the eight choices of one bit per disjunction with
QAH. For exactness **and** coherence require T too. Expect 146 masks
and five minima, QTJ and the four Q A H T choices of C or K and U or V.
No least set in either case. Report the cost of each alternative.
Do not charge a subject for executing the entire set of alternatives.

For logical cost, reserve the full installation before a row is
known. Charge one setup and one output for the decision. Each selected
control costs one observation, one check and one fee. Fees are 3 for
J and 1 otherwise. Add two rounds to the longest delay. Delays are 5
for J, 3 for C, 2 for K, B and V, and 1 otherwise. Work for QJ should
be 10, with 7 rounds. QTJ costs 13 with 7 rounds. Each six-control
alternative costs 20 with 5 rounds for C or 4 for K. Record the rights
allocated and the records each desk may see separately. These prices
charge for mediation. The original policy evaluation is common to
all choices. Report any additional compilation or verification work.

The cycle criterion should fail. At tick 3 the cloud and cluster chain
alone cannot distinguish Ada and Gus by their two local groups and
local approval. With fresh approval both groups are still old. A
current group read at either end resolves the conflict. Conversely
put the same current bit at three desks in a cycle. Each desk can
decide locally with no additional authority. The replacement criterion
must use actual distinguishable histories and authorizations.

## Comparisons and falsifiers

1. Run ordinary reachability on the same timed edges with positive
   group membership, a positive approval and the actual local exception.
   Omit distinctions between role codes and audience checks on the
   three regular routes. Expect agreement on Ada at home and on Fay.
   Expect excess routes for Ben and for Cy in production. With timed
   edges the graph should find Eli's mixed-age paths. Using current
   source facts at every edge would miss them.
2. Give a conventional solver the same interpreters, times, scope,
   controls and costs as the compiler. Expect exact agreement. Independently
   enumerate the masks, check all rows and minimize by inclusion.
   Report ties, build and checking costs, and elapsed times separately.
3. Reject changed roles, audiences, expiry boundaries, witnesses,
   cuts, centralization masks and reference answers. Any difference
   from this sheet requires a public discrepancy record before a
   correction. An informed solver tie rules out an advantage over
   equally informed search in this comparison.
