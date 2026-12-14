# PR #149 verification

**Verification in progress.** The new graph proofs are on the branch. The fresh build, kernel replay, declaration audit and paper checks for Part V are pending. The previous [order-twelve receipt](https://github.com/derekblair/math-proofs/blob/3f0558d3e3c3c5d3095da8f1cf006fecb221c745/VERIFY-149.md) records the completed checks for Parts I–IV.

This [draft PR](https://github.com/derekblair/math-proofs/pull/149) proves the eight-cut theorem for **arbitrary shore orders**. [Part V](#part-v--eight-cut-theorem-for-arbitrary-shores) gives the argument and the remaining scope. Parts I–IV record the baseline and independent results for special cases.

## Part I · Baseline

At `7d980fd74aae04cb8e1c950d53a238c3ea9e2a91` the two library files checked a nine-vertex guard calculation and a 22-vertex fixture's two matching enumerations and alternate ordering. These finite computations did not imply the cut theorems. The [first receipt](https://github.com/derekblair/math-proofs/blob/a80c41b928b9970785e570aa7906f5e7cbe7efce/VERIFY-149.md) recorded the twelve-module intermediate result. The six-cut theorem was complete but the eight-cut support argument still required `IsEmpty EightCutParityModel`.

On resuming at `c19476dde5ed125459a53b6d12c7310264ba951b`, I found the 13 refutations and their application to the support theorem already on the branch. I checked the graph statements and the certificate reduction, extended the proofs and rebuilt the entire scope. The earlier receipt records that run.

## Part II · What the graph theorems prove

Let `R` be a Hamilton cycle of a finite simple 4-regular graph. Suppose the remaining edges form two blue cycles spanning complementary vertex sets `X` and `Xᶜ`. Count cut edges by label, permitting coincident endpoints. Cycles are undirected edge sets.

* [Six edges](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.sixCut_twoCycle_headline` gives another all-six Hamilton cycle or at least nine distinct two-element subsets of the cut, each the exact crossing set of a Hamilton cycle. Either alternative implies a second cycle.
* [Eight edges with a support condition](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.eightCut_support_headline` gives a second Hamilton cycle using two, four or eight cut edges when either singleton support graph or either complement lacks a perfect matching. A singleton support edge requires a spanning path and a complementary three-path cover on the remaining labels. The complement uses the 28 unordered pairs of distinct labels.
* [Eight edges with a short shore](lean/MathProofs/Sheehan/Main.lean) — `Sheehan.eightCut_short_shore_headline` gives the same conclusion if either shore has at most twelve vertices, without a matching condition or a bound on the other shore. The [short-shore argument](lean/MathProofs/Sheehan/EightCutShort.lean) constructs the required covers directly on the square and pentagon.
* [Obstructions](lean/MathProofs/Sheehan/WeakConnectivity.lean) — for each positive `k`, a single four-vertex-connected simple quartic graph on `40k` vertices has a family of `7^k` distinct Hamilton cycles failing the weak blue-domination criterion. [Packing](lean/MathProofs/Sheehan/QuarticPacking.lean) bounds the largest distance-three packing in any simple quartic skeleton of order `m` between `⌈m/17⌉` and `⌊m/5⌋`. The [22-vertex graph](lean/Mathproofs/Combinatorics/SheehanFixtureConnectivity.lean) is also quartic and four-vertex-connected, by four internally disjoint routes from each of four roots.

These statements correspond to the dossier's [six-cut dichotomy](research/reports/2026-11-29-sheehan-three-cut/sheehan-six-red-cut-two-blue.md), [eight-cut support theorem](research/reports/2026-11-29-sheehan-three-cut/sheehan-eight-support.md) and [exponential obstruction family](research/reports/2026-11-29-sheehan-three-cut/MANY-HAMILTON-WEAK-OBSTRUCTIONS.md). The [proof map](lean/docs/sheehan-hamilton-switching-cuts.md) also covers the Berman and Thomason parity theorems, four-cut switching with its precise mark restrictions, the alternating-rectangle criterion and the odd-shore family.

### How the certificate premise was discharged

[EightCutParity](lean/MathProofs/Sheehan/EightCutParity.lean) constructs the parity data under the assumption that no other Hamilton cycle uses two, four or eight cut edges. The proof imposes no condition on six-crossing cycles. The missing-matching restriction on one shore is added only for the support theorem. [ModelReduction](lean/MathProofs/Sheehan/EightCutCert/ModelReduction.lean) identifies all 105 matchings, proves the eight-bit profile identities and reduces the odd pairing to 13 representatives. Its `origClause_sound` proves the original clauses on 448 Boolean variables from the model. The [kernel checker](lean/MathProofs/Sheehan/EightCutCert/RupKernel.lean) proves soundness of reverse unit propagation. Across `Orbit00` through `Orbit12`, the proof checks 7,679 initial clauses and 2,741 derived clauses, ending in an empty clause for each representative. Thus [`Sheehan.EightCutParity.eightCutParityModel_isEmpty`](lean/MathProofs/Sheehan/EightCutCert/Unsat.lean) supplies the premise of `eightCut_support_second_hamilton_of_unsat`. The exported graph theorem takes no SAT or certificate-validity premise. The dossier's separate 737,806-step external refutation is unnecessary.

## Part III · Support-free eight-cut theorem through order ten

The starting head was `8ad8a0967457e9271cdb806ec1380b297f10a7fe`. The two GitHub builds on that commit were queued at the initial check. Both later passed ([first run](https://github.com/derekblair/math-proofs/actions/runs/49165728951/job/151244688438), [second run](https://github.com/derekblair/math-proofs/actions/runs/49165724472/job/151244673886)). These results apply only to the starting commit. The branch already contained the then-current base `f0a66022fe9b7eec848bc0075aabe561c883d7dc`. The subsequent base updates through `1b5b27b92b65a74729239bc75202a4b1fa0a23c7` preserved both families of imports and catalog entries. None of those base updates changed the scoped Lean sources, pins or audit.

That stage covered **6, 7, 8, 9 and 10**. Either shore can be short, the other has arbitrary size, and cut edges may share endpoints. No six-crossing splice is required. The conclusion still prescribes **two, four or all eight** crossing edges on a Hamilton cycle distinct from the reference.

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

## Part IV · Support-free orders eleven and twelve

The [order-twelve verification](https://github.com/derekblair/math-proofs/blob/3f0558d3e3c3c5d3095da8f1cf006fecb221c745/VERIFY-149.md) checked 250 modules and 16,025 declarations. The original dossier files remained data only. I generated new witnesses from the cyclic graph formulation in separate scratch space.

**Claim.** In the two-cycle setting of Part II with exactly eight crossing edges, either `X.card ≤ 12` or `Xᶜ.card ≤ 12` suffices. The second cycle uses exactly two, exactly four or all eight crossing edges. Neither a bound on the larger shore nor a restriction on singleton support occurs in the theorem.

**Why the enumeration is exhaustive.** [Choose a maximal binary word](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Range.lean) for the red diagonals over all cyclic numberings. For each prefix, the all-zero and all-one suffixes give the lower and upper words. Every completion includes the lower edges and is contained in the upper set. [Successor checks](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Interval.lean) account for consecutive prefixes, and `combine` joins half-open batch ranges. The ranges run from zero to the exclusive upper bound `2^44` or `2^54`. [Pruning](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Prune.lean) checks each size, degree, symmetry or closed-component obstruction. The proof allows ties in the choice of a maximal word.

**Why the witnesses suffice.** A [bit column](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Bits.lean) gives one bit per interval. [Cover](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Cover.lean) proves the pointwise degree, endpoint multiplicity and reachability checks give actual path covers. [Pool](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Pool.lean) checks that the two-covers use available edges and have the claimed port labels. [Block](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Block.lean) rules out an entire list of possible odd completions. The [batch theorem](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Check.lean) validates every active witness and handles exceptional cases using the original walk verifier. Multiple kernel reductions limit memory use. The [decoder](lean/MathProofs/Sheehan/EightCutCensus/Parallel/Decode.lean) supplies ordinary natural numbers. The soundness theorem applies to arbitrary input tables.

| Order | Diagonals | Batches | Intervals | Column certificates | Walk certificates | Of which use explicit partitions |
|---:|---:|---:|---:|---:|---:|---:|
| [11](lean/MathProofs/Sheehan/EightCutCensus/Order11.lean) | 44 | [16](lean/MathProofs/Sheehan/EightCutCensus/Eleven/) | 1,007,957 | 311,212 | 67 | 6 |
| [12](lean/MathProofs/Sheehan/EightCutCensus/Order12.lean) | 54 | [127](lean/MathProofs/Sheehan/EightCutCensus/Twelve/) | 15,166,203 | 4,181,008 | 1,197 | 276 |

The two certificate columns sum to 311,279 and 4,182,205, respectively. Adding the 27,875 certificates for sizes six through ten and the two direct sizes gives 4,521,361 cases, in agreement with the [short-side note](research/reports/2026-11-29-sheehan-three-cut/sheehan-eight-short-side.md). The proof uses no premise about orbit counts and does not certify that different witnesses lie in different orbits.

## Part V · Eight-cut theorem for arbitrary shores

This stage started from `3f0558d3e3c3c5d3095da8f1cf006fecb221c745`. The branch incorporates master through `379cd50b7e949009bb884ae26d104fb4b3dbe52b` with both sets of catalog entries and imports. The research scripts were treated solely as data. The paper describes the new argument in Sections 6.4 and 6.5.

**Exact claim.** In the setting of Part II with exactly eight cut edges, [`Sheehan.eightCut_twoCycle_headline`](lean/MathProofs/Sheehan/Main.lean) gives a Hamilton cycle different from `R` using exactly two, exactly four or all eight of those edges. The endpoints of different cut edges may coincide. There is no restriction on shore size, no matching hypothesis, and no assumption about six-crossing cycles, solver output or certificate validity.

**Why the new clauses hold.** The [graph reduction](lean/MathProofs/Sheehan/EightCutParity.lean) `eightCut_to_realized_data` retains both shore multigraphs. On one shore, partition the labels into four-element blocks `B,D`. Fix a pairing on `D` and write `I,J,L` for the three pairings on `B`. Compare the completions using `I` and `L`. A decomposition with the artificial edges split by blocks corresponds bijectively to a subset of the internal edges. This subset and its complement must be spanning two-path covers on the respective blocks whose pairings differ from their closing pairings. In the loop case a pair of coincident labels would force the same pairing on that block, so no subset qualifies. If all two-covers on `B` have pairing `J`, exactly the same subsets qualify for both completions. [`Cell.exchange`](lean/MathProofs/Sheehan/EightCutCert/Exchange.lean) proves equality of the split parities.

Whenever the two all-four profile bits differ, the following [five-literal clause](lean/MathProofs/Sheehan/EightCutCert/ExchangeRule.lean) holds. Either a cover on `B` avoids `J` or one of the four pairs in `I ∪ L` has singleton permission on that shore. If all four permissions vanished, Thomason's pair identities would make each profile bit equal to its split parity. The exchange lemma would then preclude different profile bits unless a cover avoided `J`.

**Finite proof.** [`data_to_canonical_orbit`](lean/MathProofs/Sheehan/EightCutCert/ModelReduction.lean) transports the exchange rule through the same two relabellings as in Part II. The [checker](lean/MathProofs/Sheehan/EightCutCert/Lines/Clauses.lean) validates the compared cells and their profile bits. It rejects the missing-matching clause type. The remaining clauses follow from split parity and splicing. A SAT solver was used to find propagation traces in scratch space. Each initial clause and every reverse unit propagation (RUP) step is checked in the kernel. The following counts come from the checked-in tags and hint lists. The exchange column is included in the initial count.

| Case | X word | Y word | Initial | Exchange | RUP steps | Hints |
|---|---:|---:|---:|---:|---:|---:|
| [00](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit00.lean) | 1 | 128 | 815 | 104 | 343 | 5,213 |
| [01](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit01.lean) | 1 | 129 | 400 | 24 | 156 | 1,239 |
| [02](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit02.lean) | 1 | 132 | 1,030 | 113 | 418 | 7,419 |
| [03](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit03.lean) | 1 | 133 | 419 | 17 | 151 | 1,781 |
| [04](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit04.lean) | 18 | 8 | 1,083 | 142 | 473 | 7,856 |
| [05](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit05.lean) | 18 | 24 | 899 | 67 | 307 | 4,327 |
| [06](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit06.lean) | 18 | 140 | 1,085 | 53 | 458 | 8,674 |
| [07](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit07.lean) | 18 | 141 | 711 | 35 | 275 | 3,538 |
| [08](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit08.lean) | 24 | 8 | 348 | 26 | 129 | 1,229 |
| [09](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit09.lean) | 24 | 10 | 536 | 31 | 170 | 1,787 |
| [10](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit10.lean) | 24 | 18 | 901 | 46 | 261 | 3,182 |
| [11](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit11.lean) | 24 | 44 | 223 | 6 | 77 | 628 |
| [12](lean/MathProofs/Sheehan/EightCutCert/Lines/Orbit12.lean) | 24 | 173 | 965 | 69 | 326 | 4,788 |
| Total | | | 9,415 | 733 | 3,544 | 51,661 |

[`Lines.refute`](lean/MathProofs/Sheehan/EightCutCert/Lines/Unsat.lean) derives a contradiction in every row. [`Lines.admissible` and `eightCut_twoCycle_second_hamilton`](lean/MathProofs/Sheehan/EightCutCert/Lines/Result.lean) apply the result to the actual shores. This proof is independent of the short-shore census and the support-only refutations.

**Local rerouting.** [`Sheehan.hamilton_reroute_small_boundary`](lean/MathProofs/Sheehan/SmallBoundary.lean) holds in any finite simple graph with a Hamilton cycle `R` and an edge-disjoint cycle on a proper vertex set `X`. If at most four edges of `R` leave `X`, another Hamilton cycle preserves the crossing set and every edge choice inside `Xᶜ`. Close the red paths on `X` by the one or two pairs from outside and keep all the artificial edges together by Thomason parity. Restore the unchanged outside paths. The [cut-size lemma](lean/MathProofs/Sheehan/FourCutSwitching.lean) supplies positivity and evenness. Combined with the six- and eight-cut results this proves [`Sheehan.twoCycle_small_cut_headline` and `Sheehan.twoCycle_cut_at_least_ten`](lean/MathProofs/Sheehan/Main.lean).

### Remaining scope

Sheehan's conjecture remains open. A uniquely Hamiltonian quartic graph with two complementary cycles would need **at least ten** edges between them. With more complementary cycles, the local rerouting result still requires at least six red edges leaving each such cycle. These necessary conditions do not rule out all larger cuts.

For the [locked-matching fixture](research/reports/2026-11-29-sheehan-three-cut/BOTH-FIXED-MATCHINGS-LOCKED.md), Lean verifies that each phase of the enumeration returns 22 entries and one passes the connectivity test. It also checks an alternate cyclic ordering, regularity and vertex connectivity. The formalization does not yet prove that the enumeration represents every Hamilton cycle retaining the matching, that every minimum edge cut isolates a vertex or that the graph has exactly 5,051 Hamilton cycles.

Further claims outside this audit include the lift for arbitrary quartic skeletons, the remaining four-cut census and nonaligned cases, multi-component extensions and exploratory notes. The standalone research files are outside the library build.
