# Lean checkpoint for exact binary two-survivor capacity

Pinned compiler: Lean 4.27.0 (db93fe1608548721853390a10cd40580fe7d22ae). The primary file is `TwoSurvivorCapacity.lean`; the small dependency-free `ExactTwoRows.lean` and `SmallRatioArithmetic.lean` are independent accounting checks. The .lean sources are self-contained relative to the pinned standard library/Mathlib, with no repository project imports.

## What the main theorem means

`DeletionTwo.samples` is the finite set of unordered two-element subsets of the n numeric positions. `sampleWord` reports the bits at the minimum and maximum positions, and `uniformChannel` divides the exact output multiplicities by binom(n,2). The channel alphabet is all functions Fin n → Bool. The row count proof establishes the two binomial diagonal counts and total product of opposite orientations; each sorted word and its complement concentrate all mixed mass in one orientation.

`FiniteInfoRadius.CapacityAt lg W r` says every normalized prior on the *full* finite alphabet has mutual information ≤r and some normalized prior attains r, using ordinary finite entropy sums. `capacity_via_finite_minimum` proves the exact equality in natural-log units, parameterized by the log function on a linearly ordered field satisfying the five standard scalar laws. It chooses an interior Hamming weight j minimizing h(coalesced row)/s by finite minimization, chooses r>0 such that lg r is the negative of that minimum, and proves exact attained value lg(2(1+r)). `capacity_at_minimum_ratio` exposes the result for any specified minimizing j. The constructive proof uses the two constant words, sorted word of weight j and its complement. The finite KKT proof includes Gibbs nonnegativity, exact marginal decomposition, entropy coalescence, prior pushforward, and feasibility of the prior weights.

Exact Real instantiation is routine once the analysis cache is hydrated: positive monotonicity (`Real.log_le_log_iff`), quotient law (`Real.log_div` using nonzero hypotheses), `Real.log_le_sub_one_of_pos`, `Real.log_one`, and positive surjectivity by `r := Real.exp x`, `Real.exp_pos x`, `Real.log_exp x`. These names were checked against pinned Mathlib source. The Real glue was not kernel replayed in this environment: the Log.Basic dependency family was absent, with a read-only estimate of 482 missing Mathlib imports; the shared toolchain remains unmodified. Division by ln 2 gives bits.

The **balanced** replacement j=floor(n/2) in the closed formula is not yet proved in Lean for all n. Its real-calculus proof remains the exact written proof in the earlier two-survivor dossier; the separate `SmallRatioArithmetic.lean` kernel checks all cleared comparison integers for n=2…7 and the early derivative-boundary powers n=4…7, with no axioms. This source is an arithmetic control, not a proof of the logarithmic implication or infinite tail. No theorem concerns C3 or ordinary i.i.d. deletion capacity.

## Replay

With the pinned compiler and Mathlib/dependency oleans on LEAN_PATH, run `lean -j1 --stdin < TwoSurvivorCapacity.lean`. The two independent core files require no Mathlib. Axioms shown by the included audits are standard Lean axioms only, no sorryAx and no native decide. A slow first Mathlib import pass may take several minutes on a cold cloud workspace.
