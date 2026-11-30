# Kernel-checked building blocks for the global ambiguity gap

These files mechanize substantial parts of the neighboring written half-degree gap proof. Run `bash path/to/verify.sh` from a math-proofs checkout with its pinned Lake dependencies built. The check isolates compiled modules in a temporary directory. This is partial verification, not an end-to-end theorem claim.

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

The remaining integration includes combining the actual witness extraction, literal trace exclusions and length transfer into one end-to-end asymptotic theorem. The sharp binary examples and PSPACE argument are written, not formally verified by these modules. All displayed axioms are Lean's standard ones; no `sorry`, project-specific axioms, or untrusted native evaluation are used.
