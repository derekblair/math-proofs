# Structural and density restrictions for the empty-set-free height-six Frankl problem

The problem here asks for a strict majority in a finite nonempty union-closed family that excludes the empty set and has at most six members in an inclusion chain. This report excludes several regimes, not the full case.

- [Exact pair deletion clique and full-pair branch](frankl-height-six-full-pairs.md), with separate large- and small-case arithmetic checks.
- [Dense exact pair deletions](frankl-height-six-dense-pairs.md), with the shared disjoint-edge charge and thresholds expressed for exact missing pairs.
- [Rank-two lines and large planes](frankl-height-six-two-large-planes.md), a complementary all-singleton-deletions result that assumes short rank-two lines but not many exact pairs.
- [Additional structure](frankl-height-six-structural-restrictions.md) and the Lean union-closed height/VC dimension bound.

The combinatorial and Jensen arguments are written proofs; the Lean companions check designated supporting facts rather than the full density or height-six theorem. Run the JavaScript replays here and check each Lean file individually with Lean 4.34.1 and Mathlib. No priority claim.

- [Rank-three trace and overlap restrictions](frankl-height-six-rank-three-traces.md) eliminate the bounded-size missing-pair-plane subcase asymptotically when the missing-pair graph contains a triangle. The exact local trace replay is `node frankl-rank-three-trace-replay.js`.

- [Projection witness screen](frankl-height-six-projection-pair-screen.md) gives an exact pair-closure test, directed support and packing deductions, and an independent small exact replay.

- [A large pair closure is necessary](frankl-height-six-large-pair-closures.md) excludes bounded pair closures at large ground size with all singleton deletions, without a minimal-counterexample assumption. It proves a cube-root line or square-root plane dichotomy.

- [Short lines force linear family size](frankl-height-six-linear-size.md) proves at most $(10+o(1))n$ members when the longest rank-two line is bounded, and extends to line sizes $o(n^{1/9})$. The large pair-closure note also shows that positive exact-pair density forces a line of linear size.

- [A strict short-line gap](frankl-height-six-short-line-gap.md) improves the upper bound to $|F|\le (4-2\eta)n$ for short lines and some absolute $\eta>0$. Combined with the known lower bound, this rules out sufficiently large minimum height-six counterexamples with all co-singletons and rank-two line size below a constant times $n^{1/9}$.

- [Remove the co-singleton assumption](frankl-height-six-short-lines-no-cosingletons.md): every sufficiently large smallest height-six counterexample must have a rank-two complement closure of size at least $c n^{1/9}$, even with missing singleton deletions. General height six remains open.

- [Cube-root lines are necessary](frankl-height-six-cuberoot-lines.md): a fifth-moment refinement increases the lower bound on rank-two complement closure size to $c n^{1/3}$, still without a co-singleton assumption.

- [Long-line near-covers](frankl-height-six-rank-two-near-cover.md) rules out one rank-two line missing at most $\beta\sqrt n$ points for fixed $\beta<\sqrt2$, and two long rank-two lines jointly missing at most $\gamma\sqrt n$ for fixed $\gamma<1$, without a co-singleton assumption in minimum counterexamples.

- [A rank-two line must leave order $n^{2/3}$ points outside](frankl-height-six-line-exterior-two-thirds.md) strengthens the single-line bound to more than $n^{2/3}/100$ for $n\ge1000$, without needing all co-singletons in a smallest counterexample.

- [Square-root lines are necessary](frankl-height-six-square-root-lines.md): a covering-plane trace injection suggested by Neon XHigh replaces the clean-cross-pair count, improving the lower bound to $c\sqrt n$ with no co-singleton assumption.

- [Linear line exterior](frankl-height-six-linear-exterior.md) rules out a rank-two line leaving at most five percent of the ground outside for $n\ge2{,}000{,}000$, and at most ten percent for $n\ge10^8$. The [block-frequency proof](frankl-height-six-block-frequency.md) includes an affine sharpness example for the auxiliary cubic-moment exponent.

- [Intersecting long-line coplanarity](frankl-height-six-intersecting-long-lines.md): at n ≥ 200, intersecting rank-two lines of sizes a+1 and b+1 with ab ≥ 2n lie in a unique rank-three plane in the normalized height-six setting. Independently checked paper proof, Lean arithmetic, and exact replay; no statement about disjoint lines.

- [Near-covering pairs of long lines](frankl-height-six-disjoint-near-cover.md): For fixed exterior fraction δ<1/8, two rank-two lines of sizes at least Lδ√n that cover the rest lie in a common rank-three plane, including the disjoint case. Independent proof audit, Lean support-product injection, and exact replay.

- [Twelve-percent line exterior](frankl-height-six-twelve-percent-exterior.md): A sharper pair lower bound gives d>3n/25 for n≥10^8, with only closed singleton constituents on the line, and an asymptotic threshold (9−√57)/12. Paper proof, Lean arithmetic and exact replay.

[Sharper 5n/32 exterior bound](frankl-height-six-exterior-five-block.md): for n≥64 million, the line leaves more than 15.625% outside. The asymptotic threshold is about 15.693%, with a conditional structural filter below 18.35%.

- [Two-line near-cover exclusion](frankl-height-six-two-line-close.md): at n≥64 million, no two rank-two lines with closed constituent singletons cover 86.5% of the ground set. Both common-plane and noncoplanar cases, including arbitrary exterior singleton closures, are addressed.

- [Crowded rank-three plane exclusion](frankl-height-six-crowded-plane.md): in a common rank-three plane, the union of all selected rank-two lines of size at least n/48 stays below 86.5% for n≥64 million. It uses a plane marginal cap and the failure of any pair of heavy blocks to cover the exterior.

- [Three-line 90% near-cover reduction](frankl-height-six-three-pair-planes.md): any such three lines with closed singleton constituents force three distinct pair planes, and those planes cannot double-cover the ground. Excludes the final exactly-two pair-plane case via a bounded-preimage intersection count.

- [Three-line 90% near-cover exclusion](frankl-height-six-three-pair-planes-final.md): closes the three-distinct-pair-plane case and proves that no such three lines cover 90% at n≥64 million. The proof combines fixed plane traces, exterior marginal concentration, and the singleton count. The full height-six problem remains open.

- [Sharper one- and two-line bounds](frankl-height-six-exterior-low-plane.md): a single line leaves more than 16.7% outside, and two lines cover less than 85.8%, under the same singleton hypotheses at n≥64 million. Includes the low-trace quadratic count, Lean scalar checks, and exact replays.

- [Four-line 94% near-cover exclusion](frankl-height-six-four-line-94.md): rules out four such lines covering 94% for n≥64 million. The rank-three pair graph and the exterior trace argument cover both coplanar and noncoplanar patterns. The full height-six problem remains open.

- [Five-line 97% near-cover exclusion](frankl-height-six-five-line-97.md): excludes five such lines covering 97% at n≥64 million, handling every arrangement of coplanar triples.
- [No-cutoff bound for three distinct pair planes](frankl-height-six-three-pair-distinct-no-cutoff.md): (6−η) times the three-line union size is at most 4n+η, where η is the sum of reciprocals of the private line sizes. In particular, the union is below 67% when each private size is at least 1,000.

- [Universal plane marginal and long-line structure](frankl-height-six-universal-plane.md): each rank-three plane has at most 3t/5+11n/5 containers. Above the separate t/2+11n/4 threshold, six rank-two closed sets cover its exterior. This also bounds superlinear-size families to three linear-sized lines at any fixed size fraction, all coplanar if three are present.

- [Linear family-size bound for minimum height-six counterexamples](frankl-height-six-linear-39.md): at n≥64 million, such a family has at most 78n sets. At most three length-2,001 lines survive the high-size case; then a rank-by-rank exterior marginal argument contradicts the remaining coverage. The linear size regime remains unresolved.

- [Full Lean proof of the no-cutoff three-plane bound](frankl-height-six-three-pair-distinct-no-cutoff-full.lean): kernel-verifies the finite-family theorem, including the rank, trace, incidence and avoidance arguments. This is distinct from the scoped inequality checks for the other reports.

- [Full Lean proof of the plane cap and six-line cover](frankl-height-six-universal-plane-full.lean): independently kernel-checked finite-family theorems with full greedy closure, incidence and atomic trace proofs.

- [40n bound for minimum height-six counterexamples](frankl-height-six-linear-20.md): improves the earlier 78n to 40n using retained-plane simultaneous recovery. Includes exact Lean recovery, conditional full propagation, and independent replay. The full height-six conjecture remains open.

- [Explicit finite reduction at height six](frankl-height-six-finite-reduction.md): a smallest counterexample must have fewer than 10^24 ground points. The range below is not enumerated. Includes exact Lean witness-transfer and arithmetic proofs, with full argument in the report.

- [Sharper explicit finite cutoff](frankl-height-six-finite-tighter.md): a minimum height-six counterexample must have fewer than 3×10^15 ground points. Improves the line size constant to 6,000√n and uses the stronger of two plane-size sums. The remaining range is not enumerated.

- [1.7 billion ground-point cutoff](frankl-height-six-finite-billion.md): repeated block-incidence feedback makes the smallest-counterexample cutoff substantially smaller. Includes a symbolic Lean elimination under the displayed incidence inputs, all 63 exact plane inequalities and independent replay; the remaining finite range is not enumerated.

- [64 million ground-point cutoff](frankl-plane-cap-64m.md): a new rank-three structural occupancy cap rules out all large planes in the linear-size range. An independently audited written proof, two Lean companions and an exact geometry replay are included. The remaining finite interval is unresolved.

- [1.12 million ground-point cutoff](frankl-1120k-cutoff.md): the universal plane cap reduces the high-mass bridge cost; a rank-three intersection-line incidence bound closes low mass down to the new threshold. The symbolic feedback is Lean-checked. The finite range remains unresolved.

- [990,000 ground-point cutoff](frankl-990k-cutoff.md): a stronger plane cap and high-mass bridge, plus refined line feedback, put any smallest height-six counterexample below one million labels. The finite range remains open.

- [80,000 ground-point cutoff](frankl-80000-cutoff.md): a new projected-block triple count and an improved high-mass bridge put any smallest normalized height-six counterexample below 80,000 labels. Includes exact Lean algebra and a 55-comparison independent replay. The smaller finite range remains open.

- [50,000 ground-point cutoff](frankl-50000-cutoff.md): bound total occupancy of long projected lines, sharpen the terminal cubic and use the rank-four size-dependent marginal bound. An independently checked written finite reduction with exact Lean algebra and replay; the range below remains unresolved.

- [35,000 ground-point cutoff](frankl-35000-cutoff.md): remove highly occupied projected line stars before a fourth-moment count, then use the [third-intersection structural bound](frankl-ambient-third-intersection.md) for the ambient rank. Exact rational table, Lean checks and written geometric proof. The range below remains unresolved.
