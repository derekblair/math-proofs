# Jump counts in chain substitutions

[Preprint](../../preprints/compressed-jump-number/paper.pdf) · [Source](../../preprints/compressed-jump-number/paper.tex) · [Module directory](../MathProofs/CompressedJump/) · [Verification record](../../VERIFY-150.md) · [Research dossier](../../research/reports/2026-11-29-compressed-jump-number/)

**Partial verification of the algorithmic headline of PR #150.** The compact witness and support theorems hold for every finite poset of types and all positive lengths. The executable generator now has unconditional correctness and size proofs. The draft's elementary operation count remains open.

Import `MathProofs.CompressedJump.Main`. All names below are in `CompressedJump`. The repository umbrella [Mathproofs.lean](../Mathproofs.lean) imports this family.

## Input and result

Let `types : List α` enumerate a partial order without duplicates and cover all of `α`. Give each type `x` a positive length `L x`. Write `q = types.length` and `N = (inflate L types).length`. Every copy of a smaller type must occur before every copy of a larger type. Equal types denote successive elements of that chain.

- `Legal w` forbids a strictly smaller letter later in the word. `Fits L w` adds exact counts. The cost `edge (some x) y` is 1 if `x ≤ y` fails. On a legal word this is precisely incomparability. An absent predecessor costs zero. `score p` retains the incoming edge and `jumps` starts with none.
- A `Code α` is a list of base-word and natural-exponent pairs. `decode` specifies its expansion. The verifiers can process zero powers and empty bases. Theorems use natural numbers and concern values and lengths. Binary encoding costs are separate.
- **[Proved]** [`spectrum`](../MathProofs/CompressedJump/Main.lean) constructs, existentially, a legal quotient permutation `u` and a maximizing code `d`. An extension of score `t` exists exactly when `jumps u ≤ t ≤ scan none d`. Every such score has a `Witness q N L t` with at most `(5q+4)q` factors, base length at most 2 and exponents at most `N`. No optimum, cut or priority certificate is assumed. For the empty quotient both endpoints are zero.
- **[Proved]** Given any feasible high code with `F` factors of width at most `b ≥ 1` and any quotient extension of score at most the target, `quotient_target` realizes the target up to the high score with at most `F+1+2q` factors of width at most `b`. The high code need not be optimal. The auxiliary `small_bracket` and `small_target` reduce the residual interpolation to at most `2q` explicit letters. `fill` restores all multiplicities by powers.
- **[Proved]** `Batch.checked_traces` starts from any feasible word and a complete type list. There exist offsets, a Boolean pair table and sequential ranks such that `Batch.check` recognizes exactly the feasible codes of the given score following the labelled rule. Some code is accepted. Every accepted code maximizes jumps. Existence of an initial feasible word follows by `legal_order` and inflation. The size bound for the same word follows separately from `Scheduler.exact_code`.
- **[Proved]** [`greedy_generation`](../MathProofs/CompressedJump/Main.lean) states that `Scheduler.produce types L` is feasible, is the projection of a sequential GreedLex order and attains the maximum against every feasible word. The output is `Small q N`, with at most `2(4q+10)q` powers of width at most `2q` and exponents at most `N`. Equal strict successor sets use the larger position in the input list. `Scheduler.produce_eq` gives equality with **every** literal greedy word obeying this convention. The width-2 construction in `spectrum` allows rearrangement.
- **[Proved]** `Scheduler.Work.measured_spec` gives the same code with an audit log. With `B = 2q` and `f = 2(4q+10)q`, it bounds the log by `fB` queries, scheduling at most `3fB` power tests, `12fB²` literal test letters and `fB(B+1)q` division rows. Zero divisors skip the division. Positive divisors are at most `B`, dividends at most `N+B` and trial multiplicity products at most `(N+1)B`.
- **[Proved]** `certify_sound` is independent of the ranks. If a feasible code matches a checked weighted cut bound, it is optimal. `certified_targets` then decides targets above the supplied quotient score by comparison and gives a size bound. `alternating_maximum` covers two incomparable chains of arbitrary positive lengths.

## Proof map

| Modules | Main steps |
| --- | --- |
| [Basic](../MathProofs/CompressedJump/Basic.lean), [Interval](../MathProofs/CompressedJump/Interval.lean) | `minimum_iff` uses deletion and constant inflation. `repair` handles a two-jump difference between adjacent choices. `interval` and `support_interval` interpolate by induction, including a fixed predecessor. |
| [Power](../MathProofs/CompressedJump/Power.lean), [Runs](../MathProofs/CompressedJump/Runs.lean), [Sample](../MathProofs/CompressedJump/Sample.lean), [Target](../MathProofs/CompressedJump/Target.lean) | `verify_iff` uses at most two copies per factor for precedence, multiplication for counts and an affine score per factor. `split_code`, `score_cut`, `sample`, `fill_spec` and `short_suffix` give the one-cut target proof. |
| [Pairs](../MathProofs/CompressedJump/Pairs.lean), [Alternate](../MathProofs/CompressedJump/Alternate.lean), [Blocks](../MathProofs/CompressedJump/Blocks.lean) | Zip sorted halves of an even interior. At most twice the alphabet size many distinct pairs occur. Orient their powers to preserve both boundary adjacencies. `pack_clean` handles the endpoints and either parity. |
| [Padding](../MathProofs/CompressedJump/Padding.lean), [Compression](../MathProofs/CompressedJump/Compression.lean), [Main](../MathProofs/CompressedJump/Main.lean) | `pad_one` restores a type's deficit at a cost of at most three extra factors. Before the first exhaustion all used types form an antichain. `compress` preserves the multiset, score and outgoing predecessor in every incoming context. `bounded_witness` removes empty bases. |
| [Priority](../MathProofs/CompressedJump/Priority.lean), [Ranks](../MathProofs/CompressedJump/Ranks.lean), [Greedy](../MathProofs/CompressedJump/Greedy.lean), [Literal](../MathProofs/CompressedJump/Literal.lean) | `Priority.yank` exchanges minimal labels under a local condition on private successors. `exists_injective` uses positional sums with distinct low digits. `literal_optimum` gives attainment and optimality of the literal greedy rule. |
| [Signatures](../MathProofs/CompressedJump/Signatures.lean), [Sequential](../MathProofs/CompressedJump/Sequential.lean), [Expansion](../MathProofs/CompressedJump/Expansion.lean) | Descending lists of cover ranks give the exchange condition and conversely under injectivity. `exists_sequential` and `lex_maximum` apply to distinct labels. `number` labels each copy by its type and number of later copies in reverse natural order. Projection preserves legality and score. |
| [Batch](../MathProofs/CompressedJump/Batch.lean), [Trace](../MathProofs/CompressedJump/Trace.lean), [Depth](../MathProofs/CompressedJump/Depth.lean), [CheckTrace](../MathProofs/CompressedJump/CheckTrace.lean) | `Offsets.cover` and `Offsets.depth` justify quotient offsets. `same_depth` reduces ties to the first common depth. `test_iff` uses affine comparisons at the two ends of the interior and separate first and last copies. `trace_iff`, `exact_traces` and `checked_traces` connect the Boolean tests to labelled GreedLex. |
| [Round](../MathProofs/CompressedJump/Round.lean), [Layer](../MathProofs/CompressedJump/Layer.lean), [Rounds](../MathProofs/CompressedJump/Rounds.lean), [Dominant](../MathProofs/CompressedJump/Dominant.lean) | In a fixed active set, extract a top round. With an unchanged group the second and third full rounds coincide. Before the first tie, interleave the unique leader with an unblocked competitor walk. |
| [Phase](../MathProofs/CompressedJump/Phase.lean), [Exact](../MathProofs/CompressedJump/Exact.lean) | Retain the incoming edge at each phase boundary. `pack_run` and `exact_code` give at most `(4q+10)q` factors of width `2q` for the unchanged word. |
| [Solve](../MathProofs/CompressedJump/Solve.lean), [Private](../MathProofs/CompressedJump/Private.lean), [Pool](../MathProofs/CompressedJump/Pool.lean), [Compare](../MathProofs/CompressedJump/Compare.lean) | Compute heights by increasing strict successor count. Evaluate ordered pairs by increasing first common depth. Compare the best private successor on each side using at most one candidate per type. `bits_eq` proves agreement with the reference ranks on overlaps. |
| [Preview](../MathProofs/CompressedJump/Preview.lean), [Limit](../MathProofs/CompressedJump/Limit.lean), [Frontier](../MathProofs/CompressedJump/Frontier.lean), [Longest](../MathProofs/CompressedJump/Longest.lean) | `accepts_iff` decides a prefix. Inventory limits and affine inequalities bound the exponent by `m`. Test `m`, truncated `m-1`, and `1`. `longest_spec` optimizes expanded prefix length over the allowed widths. |
| [Parse](../MathProofs/CompressedJump/Parse.lean), [Generate](../MathProofs/CompressedJump/Generate.lean), [Schedule](../MathProofs/CompressedJump/Schedule.lean), [Produce](../MathProofs/CompressedJump/Produce.lean), [Order](../MathProofs/CompressedJump/Order.lean) | An interior suffix of a power consists of a repeated rotation and a short fragment. Two longest choices pass each reference boundary. `emit_suffix` supplies the fuel proof and `produce_eq` gives the specified word. `legal_order` provides the initial existence witness for `greedy_generation`. |
| [Magnitudes](../MathProofs/CompressedJump/Magnitudes.lean), [Division](../MathProofs/CompressedJump/Division.lean), [Query](../MathProofs/CompressedJump/Query.lean), [Ledger](../MathProofs/CompressedJump/Ledger.lean), [Checks](../MathProofs/CompressedJump/Checks.lean), [Accounting](../MathProofs/CompressedJump/Accounting.lean) | Count the actual query log and the scheduled trials, letters and division rows, including work that short circuiting may skip. `input_bounds`, `trial_product` and `measured_spec` bound numeric operands. |
| [Bulk](../MathProofs/CompressedJump/Bulk.lean), [Stride](../MathProofs/CompressedJump/Stride.lean), [Direct](../MathProofs/CompressedJump/Direct.lean), [Events](../MathProofs/CompressedJump/Events.lean), [Terminal](../MathProofs/CompressedJump/Terminal.lean) | Separate local results for the draft's direct scheduler. `tied_prefix` and `paired_prefix` justify whole batches. `gap_exact`, `paired_end`, `growth`, `tied_short` and `dominant_short` justify the strict gap cutoff and local progress and transition bounds. |
| [Cut](../MathProofs/CompressedJump/Cut.lean), [Certified](../MathProofs/CompressedJump/Certified.lean), [TwoChains](../MathProofs/CompressedJump/TwoChains.lean) | `Cut.upper` budgets 2 per deleted label, 0 per isolated label, 1 per grouped label and reserves one unit per surviving group. All incomparable survivors must share a group. Equality certifies optimality. |

## Using the generator

For example, take the order on four types `a,b,c,d` with only `a < d` and `c < d` as strict comparisons. In that enumeration give the lengths `3n,2n,3n,2n`. With `n = 10^100`, the executable example in the verification record produces `(ca)^(3n) (bd)^(2n)` and scores `10n−1`. The bridge after the last `a` goes to `b` even though `d` is now available.

For a list of types with decidable comparisons, the following Lean definitions give the code, its score and a replay using the computed table. Only the proof refers to the expanded labels.

```lean
import MathProofs.CompressedJump.Main
open CompressedJump CompressedJump.Scheduler

variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLE α] [DecidableLT α]
attribute [local instance] Scheduler.labelLT

def generateAndCheck (types : List α) (L : α → Nat) :=
  let h := heights types L
  let t := bits types L h
  let c := produce types L
  let value := scan none c
  (c, value, Batch.check types h (fun x y => t (x,y)) L value c)
```

## Which checker to use

`verify types L t c` answers feasibility of a specific code at score `t`. With an exhaustive list, `verify_iff` is a two-way specification. `certify types L c cut` additionally checks a matching upper certificate and needs no comparison table. Its rejection does not disprove optimality.

`Batch.check types offsets tie L t c` additionally tests GreedLex choices. Supply correct comparison data. Arbitrary tables are untrusted inputs and this checker alone cannot certify that they encode a sequential labelling. Its completeness and maximum guarantees use the data in `Batch.checked_traces`. The reference ranks in the proof can be very large. The executable table construction stores one Boolean per ordered pair.

## Remaining algorithmic scope

The [draft](../../research/reports/2026-11-29-compressed-jump-number/jump-compressed-greedlex.md) groups whole rounds. The direct lemmas validate a proposed group and its repeat limit given the current active set and round order. They bound the nonexhausting tail after a terminal guard by at most `2m` steps before exhaustion or entry into a tie, for `m` leading competitors. A global implementation of these rules with a proof charging every sort, lookup, phase update and literal choice at the claimed `O(q³ log(q+1))` cost remains open. The verified longest-prefix implementation tries every preview width. Its resource counts include up to quintic division rows and do not count all elementary operations. This does not disprove the faster algorithm.

The interpolation proof uses a different reduction from the draft's direct-pull procedure. Searching the written powers for the cuts and samples in polynomial bit time is argued in the preprint and has no formal cost proof here.

The [alternate endpoint formula](../../research/reports/2026-11-29-compressed-jump-number/jump-compressed-endpoints.md) requires existence of a tight cut for every instance. The upper bound alone does not establish it. The [Hasse treewidth algorithm](../../research/reports/2026-11-29-compressed-jump-number/jump-hasse-treewidth-minimum.md), specialized interval and fixed-dimensional algorithms, counting, indexing, sampling and balance supplements are separate from these results. There is no claim of a polynomial-time unrestricted minimum.
