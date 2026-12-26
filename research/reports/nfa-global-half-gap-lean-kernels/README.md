# Kernel-checked building blocks for the global ambiguity gap

These files mechanize the neighboring half-degree gap proof for arbitrary ordinary NFAs. The theorem is end to end under the explicit hypotheses in `GeneralHalfDegreeGap.lean`: 0–1 transitions and a uniform global polynomial score bound. It does not require a trim or normal-form hypothesis. Run `bash path/to/verify.sh` from a math-proofs checkout with its pinned Lake dependencies built. The check isolates compiled modules in a temporary directory.

- `SupportMatrices.lean`: natural matrix multiplication has Boolean support composition; one positive return walk amplifies multiplicity exponentially; a support-preserving bounded prefix replacement gives constant domination after any suffix. The exponential lower bound cannot fit a uniform polynomial upper bound.
- `WordRuns.lean`: matrix semantics for words and powers, and the actual within-SCC unit bound for a productive trimmed component, expressed by positive access, return and exit words and the global polynomial promise.
- `LengthPeriod.lean`: every finite-state trajectory is eventually periodic; the products of words of each exact length form one finite subset trajectory. Equal residues past a common threshold have identical attained support sets.
- `PumpMonoid.lean`: idempotent powers and the cap and intervening-gap identities for arbitrary marked blocks.
- `RamseyPairs.lean`: explicit multicolor ordered Ramsey bound on a finite color type; the four-cut interval corollary gives three adjacent subwords of the same idempotent support.
- `BadHypergraph.lean`: exact finite hyperedge incidence counts and an independent t-subset by strict averaging.
- `CrossingCharge.lean`: counting d-subsets over per-run crossed-window sets bounds the total bad subsets and connects directly to the avoidance threshold.
- `SccTraceBudget.lean`: local unit/support assumptions yield crossing-class invariance. Each small class is bounded by testing just the exponents in that class, and the sum is controlled by the corresponding binomial bound.
- `ExactShortening.lean`: constructs the finite Boolean relation monoid from natural transition matrices, lifts the eventual-period statement to actual words, and replaces a prefix to get any sufficiently large length in the same residue, retaining the suffix and acceptance with a uniform count factor.
- `TraceMatrix.lean`: the alternating natural-matrix score is exactly its finite boundary-trace sum, and the crossing-class bound applies directly to these matrix products.

- `BufferedWindows.lean`: actual list slices choose three neighboring idempotent factors inside each fixed-width disjoint window. A finite padded word-and-context key gives the pigeonholed common-type subset. The actual slice algebra yields the two-sided absorbing gap, context stability, and idempotence from a homogeneous triple.
- `ActualRunSccBudget.lean`: for any finite actual run, constructs exact SCC representatives using reachability. Both the number of literal crossing steps and the number of disjoint crossed windows are at most the number of states minus one.

- `LiteralWordRuns.lean` and `LiteralRunCrossings.lean`: each Boolean matrix-product entry counts literal finite state sequences; the SCC bound applies to those exact sequences.
- `AcceptingCrossingCharge.lean`: sums the literal initial/final state counts to the natural acceptance score, and bounds the number of bad d-subsets of actual disjoint windows by score times binomial(|Q|−1,d).

- `GoodHomogeneousWindows.lean`: applies the exact score-based bad-edge count, avoidance and Ramsey to select gap-homogeneous real windows with no accepting path crossing too many of them.
- `LiteralPathTransport.lean`: restricts and glues actual paths; piecewise matching Boolean supports preserve the exact ordered seam states of a literal accepting path.

- `WeightedBlockWords.lean` and `WeightedBlockPathTransport.lean`: literal weighted repetitions have exactly the expected length and support; any nonempty Boolean marking splits them into prefix, marked pieces, buffered gaps and suffix with exact tags. The marked transport theorem preserves all tested seam states across repeated profiles.
- `SquareScale.lean`: exact quadratic witness length choice and conversion of the score budget into the half-degree exponent after same-residue shortening.

- `SparseBudget.lean`: exact density and power inequalities convert a strict small score at fixed window density into the hypergraph avoidance budget and give the top-degree contrapositive arithmetic.
- `ExtractedWindowPieces.lean`, `SelectedWindowNotAll.lean`, and `PumpedWindowPositions.lean`: extract the actual selected input factors and their monoid identities, enumerate any nonempty set of literal pumped-window coordinates, and transport a putative path crossing those positions to the selected input positions, where the independently verified count bound forbids all crossings.

- `PositiveTraceRun.lean`, `ObservedSeamPositions.lean`, and `TraceActualPositions.lean`: a positive summand of the actual natural-matrix trace expansion produces an accepting literal state sequence that visits exactly the recorded physical block-boundary states. A literal bound on crossed seam pairs forces the corresponding large-crossing trace summands to be zero.

- `BufferedTraceIntegration.lean` and `BufferedGrowth.lean`: charge crossings along actual words. The selections in the input imply an explicit degree-d score bound for a literal quadratic-length accepting family.

- `SparseWordSelection.lean`, `QuadraticFamilyTransfer.lean`, and `EnrichedSupportTags.lean`: the low-score premise gives actual selected windows; the finite support-and-residue monoid preserves the length residue under pumping; and an accepting same-residue quadratic family transfers its degree-d score bound to every sufficiently large length in the residue class.

- `ResidueDichotomy.lean`: given the sparse-word-to-family constructor, one sufficiently long low-score word yields the eventual low branch on an entire length residue. If no such word exists, all long accepted words in that residue satisfy the exact top-degree lower bound.

- `EnrichedSelectionBridge.lean`: selects literal context, block, and gap slices from the input, derives the absorber identities and the nonempty pump, and proves unchanged enriched support plus the actual buffered family bound.

- `HalfDegreeGap.lean`: assembles a complete theorem. With global ambiguity at most a constant times (n+1)^D, D≥1, it constructs a period and a positive exact integer multiplier. In each residue either every sufficiently long accepted word has at least n^D divided by the multiplier runs, or every sufficiently large length in the residue has an accepted word with O(n^(D−1)√n) runs. An empty residue can only make the first alternative vacuous.

- `ProductiveTrim.lean` and `GeneralHalfDegreeGap.lean`: remove inaccessible or non-coaccessible states and prove exact score equality for every input, not just equality of accepted languages. The main theorem `NfaHalfDegreeGap.arbitrary` therefore applies to all ordinary NFAs.

- `ExclusiveBranches.lean`: the top-degree and half-degree alternatives are mutually exclusive on every residue of the positive period.

The sharp binary examples and PSPACE argument are written, not formally verified by these modules. All displayed axioms are Lean's standard ones; no `sorry`, project-specific axioms, or untrusted native evaluation are used.

A supplemental literature review distinguished this fixed-automaton, minimum-positive score over exact-length words from the conventional maximum ambiguity, e.g. [CONCUR 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol391-concur2026/html/LIPIcs.CONCUR.2026.3/LIPIcs.CONCUR.2026.3.html), and from [recent finite-maximum bounds](https://arxiv.org/abs/2610.08525). No exact match was found in the accessible results. Direct Google results could not be opened; priority is not claimed.
