# PR #149 verification

**Verification in progress for the extension through ten.** The [draft PR](https://github.com/derekblair/math-proofs/pull/149) now includes five more shore orders. The [previous verification](https://github.com/derekblair/math-proofs/blob/8ad8a0967457e9271cdb806ec1380b297f10a7fe/VERIFY-149.md) passed for 34 modules with 6,527 declarations, including the six-cut dichotomy, the eight-cut support and complement theorem, and the support-free result through order five.

## Part I · Baseline

At `7d980fd74aae04cb8e1c950d53a238c3ea9e2a91` the two library files checked a nine-vertex guard calculation and a 22-vertex fixture's two matching enumerations and alternate ordering. These finite computations did not imply the cut theorems. The [first receipt](https://github.com/derekblair/math-proofs/blob/a80c41b928b9970785e570aa7906f5e7cbe7efce/VERIFY-149.md) recorded the twelve-module intermediate result. The six-cut theorem was complete but the eight-cut support argument still required `IsEmpty EightCutParityModel`.

On resuming at `c19476dde5ed125459a53b6d12c7310264ba951b`, I found the 13 refutations and their application to the support theorem already on the branch. I checked the graph statements and the certificate reduction, extended the proofs and rebuilt the entire scope. The earlier receipt records that run.

## Part II · What the graph theorems prove

Let `R` be a Hamilton cycle of a finite simple 4-regular graph. Suppose the remaining edges form two blue cycles spanning complementary vertex sets `X` and `Xᶜ`. Count cut edges by label, permitting coincident endpoints. Cycles are undirected edge sets.

* [Six edges](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.sixCut_twoCycle_headline` gives another all-six Hamilton cycle or at least nine distinct two-element subsets of the cut, each the exact crossing set of a Hamilton cycle. Either alternative implies a second cycle.
* [Eight edges with a support condition](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.eightCut_support_headline` gives a second Hamilton cycle using two, four or eight cut edges when either singleton support graph or either complement lacks a perfect matching. A singleton support edge requires a spanning path and a complementary three-path cover on the remaining labels. The complement uses the 28 unordered pairs of distinct labels.
* [Eight edges with a short shore](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.eightCut_short_shore_headline` gives the same conclusion if either shore has at most ten vertices, without a matching condition or a bound on the other shore. The [short-shore argument](lean/MathProofs/Sheehan/EightCutShort.lean) constructs the required covers directly on the square and pentagon.
* [Obstructions](lean/MathProofs/Sheehan/WeakConnectivity.lean) — for each positive `k`, a single four-vertex-connected simple quartic graph on `40k` vertices has a family of `7^k` distinct Hamilton cycles failing the weak blue-domination criterion. [Packing](lean/MathProofs/Sheehan/QuarticPacking.lean) bounds the largest distance-three packing in any simple quartic skeleton of order `m` between `⌈m/17⌉` and `⌊m/5⌋`. The [22-vertex graph](lean/Mathproofs/Combinatorics/SheehanFixtureConnectivity.lean) is also quartic and four-vertex-connected, by four internally disjoint routes from each of four roots.

These statements correspond to the dossier's [six-cut dichotomy](research/reports/2026-11-29-sheehan-three-cut/sheehan-six-red-cut-two-blue.md), [eight-cut support theorem](research/reports/2026-11-29-sheehan-three-cut/sheehan-eight-support.md) and [exponential obstruction family](research/reports/2026-11-29-sheehan-three-cut/MANY-HAMILTON-WEAK-OBSTRUCTIONS.md). The [proof map](lean/docs/sheehan-hamilton-switching-cuts.md) also covers the Berman and Thomason parity theorems, four-cut switching with its precise mark restrictions, the alternating-rectangle criterion and the odd-shore family.

### How the certificate premise was discharged

[EightCutParity](lean/MathProofs/Sheehan/EightCutParity.lean) constructs the parity data under the assumption that no other Hamilton cycle uses two, four or eight cut edges. The proof imposes no condition on six-crossing cycles. The missing-matching restriction on one shore is added only for the support theorem. [ModelReduction](lean/MathProofs/Sheehan/EightCutCert/ModelReduction.lean) identifies all 105 matchings, proves the eight-bit profile identities and reduces the odd pairing to 13 representatives. Its `origClause_sound` proves the original clauses on 448 Boolean variables from the model. The [kernel checker](lean/MathProofs/Sheehan/EightCutCert/RupKernel.lean) proves soundness of reverse unit propagation. Across `Orbit00` through `Orbit12`, the proof checks 7,679 initial clauses and 2,741 derived clauses, ending in an empty clause for each representative. Thus [`Sheehan.EightCutParity.eightCutParityModel_isEmpty`](lean/MathProofs/Sheehan/EightCutCert/Unsat.lean) supplies the premise of `eightCut_support_second_hamilton_of_unsat`. The exported graph theorem takes no SAT or certificate-validity premise. The dossier's separate 737,806-step external refutation is unnecessary.

## Part III · Support-free eight-cut theorem through order ten

The starting head was `8ad8a0967457e9271cdb806ec1380b297f10a7fe`. Both GitHub build jobs were queued at the initial check. The branch already contained the base `f0a66022fe9b7eec848bc0075aabe561c883d7dc`.

The new cases are **6, 7, 8, 9 and 10**. Either shore can be short, the other has arbitrary size, and cut edges may share endpoints. No six-crossing splice is required. The conclusion still prescribes **two, four or all eight** crossing edges on a Hamilton cycle distinct from the reference.

* [Reduction](lean/MathProofs/Sheehan/EightCutShort.lean) — `second_of_no_shore` retains the actual short shore and the parity consequences of a counterexample. No matching restriction enters this reduction.
* [Coverage](lean/MathProofs/Sheehan/EightCutCensus/Search.lean) — after [cyclic numbering](lean/MathProofs/Sheehan/EightCutCensus/Frame.lean), the red paths use `n − 4` diagonals. [Maximality](lean/MathProofs/Sheehan/EightCutCensus/Symmetry.lean) justifies pruning by rotations and reflections. `check_sound` and `exhaustive` account for every branch, including insufficient remaining diagonals, an excessive degree and a closed component without labels. The proof does not assume an orbit count.
* [Parity](lean/MathProofs/Sheehan/EightCutCensus/Closure.lean) — the reference completion is odd on the other shore. Each of five lists contains an odd completion, even after any relabelling preserving the reference pairing. The proof checks the implication on all 256 coordinate words.
* [Local witnesses](lean/MathProofs/Sheehan/EightCutCensus/Certificate.lean) — one list is excluded in full. A two-cover realizing the artificial pairing on either block forces the opposite split bit to vanish. Either two supported singleton pairs force the corresponding singleton bits to vanish as well, or all three splits vanish. In either case the pair and sum equations force even parity. [Walk verification](lean/MathProofs/Sheehan/EightCutCensus/Paths.lean) checks actual edges, labels, degrees and coverage. Four ten-vertex witnesses use [explicit partitions](lean/MathProofs/Sheehan/EightCutCensus/Literal.lean) for singleton support. All other singleton tests use deletion of a blue edge joining distinct red paths.
* [Assembly](lean/MathProofs/Sheehan/EightCutCensus/Result.lean) — the [hexadecimal decoder](lean/MathProofs/Sheehan/EightCutCensus/Packed.lean) only supplies data to the same checker. `order10` joins 47 [subtrees](lean/MathProofs/Sheehan/EightCutCensus/Ten/) and smaller branches. The graph theorem has no external premise about computation, SAT, LRAT or the certificate search.

| Order | Path certificates | Symmetry | Too few candidates | Excess degree | Closed component |
|---:|---:|---:|---:|---:|---:|
| [6](lean/MathProofs/Sheehan/EightCutCensus/Order6.lean) | 6 | 15 | 3 | 0 | 0 |
| [7](lean/MathProofs/Sheehan/EightCutCensus/Order7.lean) | 29 | 70 | 13 | 2 | 1 |
| [8](lean/MathProofs/Sheehan/EightCutCensus/Order8.lean) | 242 | 439 | 100 | 13 | 16 |
| [9](lean/MathProofs/Sheehan/EightCutCensus/Order9.lean) | 2,273 | 3,323 | 942 | 269 | 187 |
| [10](lean/MathProofs/Sheehan/EightCutCensus/Order10.lean) | 25,325 | 31,816 | 11,310 | 6,156 | 2,759 |

These are counts of proof-tree leaves. The 27,875 path certificates plus the square and pentagon agree with the dossier's counts for the covered orders. The argument uses its own witnesses and does not verify the dossier's programs or require that the witnesses be pairwise inequivalent.

### Remaining scope

The [short-side note](research/reports/2026-11-29-sheehan-three-cut/sheehan-eight-short-side.md) reports 4,521,361 forest orbits for orders four through twelve. The support-free theorem forces each shore of a counterexample to have at least eleven vertices. Two orders remain outside the proof, with 311,279 and 4,182,205 reported orbits respectively (4,493,484 total). The stronger lower bound of thirteen does not follow from this verification. The unrestricted eight-cut case and Sheehan's conjecture remain open.

For the [locked-matching fixture](research/reports/2026-11-29-sheehan-three-cut/BOTH-FIXED-MATCHINGS-LOCKED.md), Lean verifies that each phase of the enumeration returns 22 entries and one passes the connectivity test. It also checks an alternate cyclic ordering, regularity and vertex connectivity. The formalization does not yet prove that the enumeration represents every Hamilton cycle retaining the matching, that every minimum edge cut isolates a vertex or that the graph has exactly 5,051 Hamilton cycles.

Further claims outside this audit include the lift for arbitrary quartic skeletons, the remaining four-cut census and nonaligned cases, multi-component extensions and exploratory notes. The standalone research files are outside the library build.
