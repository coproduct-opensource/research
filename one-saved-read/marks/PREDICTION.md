# Can three units become four?

Freeze these predictions after deriving the theorem and before writing
or running the two comparison programs. Use synthetic marks only.
Both programs share authorship, operator and host. Record disagreements
and the first results. No elapsed time advantage is predicted.

## Interface

A group has three private positions and one public report. The five
marks are a, b, c, d, e. The first three report 0. The other two
report 1 and 2 respectively. A legal input consists of three marks
with the same report. There are 29 such inputs. A legal recoding maps
marks to marks and takes each report class to a single report class.
The action on reports is thereby determined.

Allow these three operations. All unmentioned marks stay fixed.

| Operation | Changes |
| --- | --- |
| Spin | a → c, c → b, b → a, d ↔ e |
| Exchange | a, b, c → d and d → a |
| Merge | c, d → a |

For every operation, compare recoding the input before running the
transfer with recoding its output afterwards. Include the reports.
When checking a private coordinate in the first trial, require its
answer to have the input report.

## Predictions

1. **Names alone.** There are 725 recodings and 12 reversible ones.
   Of all single-coordinate rules respecting the 12 permutations,
   81 return the correct report. On a constant input the value is
   forced. There are three patterns with exactly two positions equal.
   There is one pattern with all positions different. Each pattern
   can return any of the three private marks in a representative
   labelling. The three operations together should leave exactly the
   three projections.
2. **Accounts.** Form every ordered triple of those 81 rules, allowing
   repetitions. All 531,441 triples conserve the unmarked total. For
   162 the complete histogram also agrees on every marking. Each
   two-equal pattern has three arrangements and the all-distinct
   pattern has six. Only six triples can be implemented by a fixed
   permutation of positions. Those same six should pass the three
   operations and distinguish every pair of outputs. An ordinary
   search over allowed origin maps given the same data should agree.
   A different permutation chosen for each input is a weaker contract.
3. **An extra payment.** Append the majority as a fourth mark. Use the
   first mark on ties. The transfer respects all 12 permutations. It
   distinguishes every output pair and preserves a possible influence
   of each input. Its total rises by one. At least one of the three
   recodings must reject it. With just two private colours, all four
   unary recolourings miss it. Of all 256 binary-colour rules on three
   positions, exactly eight commute with all four recolourings.
4. **All ordered pairs.** Test every ordered pair of recodings, even
   repeated ones. Of 525,625 pairs, 455,625 fix public 0 twice. The
   constant answer 0 from an empty source passes those pairs. For
   the remaining 70,000 pairs, choose an operation that moves 0 and
   call the other operation r. On inputs x, y, z return x when x = z.
   Otherwise return y if r(y) = r(z), and x in every other case.
   This rule must pass both tests on all 29 inputs and differ from
   all three projections. Check the count with a direct loop in Rust.
   The Lean obstruction proof quantifies over all pairs.
5. **Smaller palettes.** Of all 243 report tables on five named marks
   and three named reports, 60 should pass the structural criterion.
   The fibre sizes must be 3, 1 and 1 in some order. Include maps with
   unused reports. Check all smaller private sizes zero through four
   and all smaller positive report counts as well. No smaller palette
   should suffice.

## Comparison

Lean should compute the 29-input response tables for all 81 rules,
which ones pass each operation and which are projections. Write the
results to a deterministic, text-formatted file. Independently generate
the same table in Rust by closing assignments under permutations.
Compare all entries, including refusals. Check a changed answer, an
altered test outcome and a changed origin. Run the other finite grids
in Rust. Compare them with the proofs where applicable. Neither
program needs an untrusted binary, network or persistent credit.

For the comparison file use one line per rule in lexicographic order
of the 29 answers. Use digits 0 to 4 for marks a to e and list
inputs in lexicographic order. Append a space, three pass bits in
the order above, a space and the unique input index (0, 1, 2) or
a dash. End every row with a single LF.
