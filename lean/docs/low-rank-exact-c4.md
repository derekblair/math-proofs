# Counting and finding four-cycles from finite-field adjacency rank

[Paper](../../preprints/low-rank-exact-c4/paper.pdf) · [Original statement](../../research/low-rank-exact-c4/PROOF.md) · [Verification](../../VERIFY-178.md) · [Aggregate import](../MathProofs/RankC4.lean) · [Axiom audit](../RankC4Audit.lean)

The two statements in [Main](../MathProofs/RankC4/Main.lean) use a fixed finite field `K` of cardinality `q`. All names below are in `RankC4`. The vertices are finite, with orders for deterministic tie breaking. A row is a finite set of column vertices. The input contains no basis, labels or rank certificate.

* `headline K A` pairs the specification of `answer K A` with `Cost K A`. The count is the cardinality of the set of rectangles with both pairs sorted.
* `simple_headline K G h` uses the same adjacency lists on both shores, assuming only looplessness and symmetry. It pairs `undirected K G` with the cardinality of the canonical simple cycles and the same cost bound.
* `Reports s r` equates the first output with the cardinality of the specified set. The second output is absent exactly when the set is empty, and every returned tuple belongs to it. Read a tuple `((i,k),(j,l))` in cyclic order `i,j,k,l`. No condition is placed on either diagonal.

## Proof dependencies

| Step | Source | Key result |
|---|---|---|
| Slice a table by its leading coordinate | [Histogram](../MathProofs/RankC4/Histogram.lean) | `hist_eq` and `observed` identify the recurrence with the desired integer counts. |
| Check a proposed row | [Frame](../MathProofs/RankC4/Frame.lean) | `Frame.passes_iff` tests listed ones and the entire zero bin. `Frame.pivot_spec` supplies a nonzero residual entry on failure. |
| Correct one row and column | [Pivot](../MathProofs/RankC4/Pivot.lean) | `Frame.update` and `Frame.drop` put the new column span strictly inside the previous one. |
| Stop without a rank input | [Recovery](../MathProofs/RankC4/Recovery.lean) | `recovered` and `dimension` bound the final dimension, trace length and table size. `tight` and `fallback_iff` identify the exact rank on the transform branch and characterize the cubic cutoff. |
| Count fibers | [Collision](../MathProofs/RankC4/Collision.lean) | `collision` translates one coordinate of a nonzero difference. |
| Correlate tables | [Correlation](../MathProofs/RankC4/Correlation.lean) | `scaled` and `corr_eq` justify integer division by the positive scalar $(q-1)q^t$. |
| Compute all row loads | [Scores](../MathProofs/RankC4/Scores.lean) | `Frame.diff` recovers twice the codegree over the integers, including in characteristic two. `Frame.counts_eq` subtracts exactly one self-pair per row. |
| Normalize the count | [Rectangles](../MathProofs/RankC4/Rectangles.lean) | `ordered_card` identifies the literal tuples. `load_sum` halves twice using independent swaps. |
| Find a witness | [Search](../MathProofs/RankC4/Search.lean) | `located`, `totals_eq` and `correct` cover the transform and direct branches. Only one participating row needs a partner search. |
| Project to the input graph | [Cover](../MathProofs/RankC4/Cover.lean) | `projects` gives four distinct vertices. `double_cover` and `undirected_correct` account for the swap of opposite pairs. |
| Charge the evaluation | [Work](../MathProofs/RankC4/Work.lean) | `histogram_work`, `records_le` and `fast` bound the sum over the actual dimensions. |
| Bound the integers | [Arithmetic](../MathProofs/RankC4/Arithmetic.lean) and [Bounds](../MathProofs/RankC4/Bounds.lean) | `direct_bound` covers the direct list reads. `Fits.partialSum`, `Fits.dividend`, `arithmetic_bound`, `address_bound` and `word_fits` control signed intermediates, addresses and word size. |

## Interpretation of time

Write $N=|X|+|Y|+2$, $I=N+\sum_i|A_i|$, $s=\lfloor\log_2(qN^3)\rfloor+2$. The rank $d$ is the field rank of the binary incidence matrix. The fixed evaluation model charges $64((t+1)I+H_t)$ per recorded dimension, where $H_t=(t+1)q^2q^t$. It also charges a final table computation or a direct cubic scan. The resulting bound is

$$
64(q+4)q^2\,32^4\,(I+q^d)s^6.
$$

The model tabulates the finite functions, sharing a slice before its parent, accumulating frequencies in one pass and indexing input rows. One indexed operation is charged the fourth power of the word width. Section 5 of the paper gives the implementation argument. This is a mathematical cost semantics. There is no claim about the running time of reducing a Lean expression, about a particular machine implementation, or about the separate noisy-rank extension.
