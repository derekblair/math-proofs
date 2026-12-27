# A Lean-checked counterexample to Law's missing-sum-system theorem
**Scope:** a finite counterexample to Theorem 5.3.6 in Ambrose Law, *On topics related to sum systems*, 2023 PhD thesis, Cardiff University, printed p.79 ([original thesis](https://orca.cardiff.ac.uk/id/eprint/170885/1/On_topics_related_to_sum_systems_thesis%201.pdf#page=88); [repository record](https://orca.cardiff.ac.uk/id/eprint/170885/)). The finite counterexample is machine checked; this does not settle the one-hole problem or claim priority.

## Counterexample
For M=10, N=8, z=2 set D1={0,3}, D2={0,1,2,6}. Their eight modular sums are {0,1,2,3,4,5,6,9}; all distinct. The missing residues {7,8} are the required affine arc for the exhibited unit u=1 and total translation 9. More explicitly, the hypothesis concerns the complement of u([0,z-1]+t-z) in Z/M, and the claimed conclusion is D_j=u(A_j+t_j) modulo M, with the two ordinary integer factors summing to [0,N-1] and t1+t2 matching the exhibited translation.

No such A1,A2 exist even if we allow every common unit and independently chosen translations, dropping the translation-sum condition. To see this, any possible common unit must send a two-term AP to adjacent residues {7,8}, hence it is ±1. The least span of an integer representative of any translate or reflection of D1 is 3 (largest circular gap 7); for D2 it is 6 (largest gap 4). In general an integer representative set of span s<M has a wrap gap of at least M-s, so these lower bounds hold; if s≥M they are immediate. Ordinary sum spans add, so any lifted sumset has span ≥9, but [0,7] has span 7. This proves the stronger non-lift assertion.

The theorem's proof (printed p.80, [source](https://orca.cardiff.ac.uk/id/eprint/170885/1/On_topics_related_to_sum_systems_thesis%201.pdf#page=89)) imports restrictions on the normalized components from Remark 5.3.4, based on symmetry of ordinary integer sum systems. An independent source audit found these restrictions fail for the modular witness: for the exhibited u=1, normalization with zero in each factor and total shift 9 forces shifts 3,6, giving {0,7} and {0,4,5,6}. These still sum modulo 10 to [0,7], but the second is not symmetric under ordinary polynomial reversal, and the asserted max/sum-of-max conditions do not hold.

## Formal certificate
[`certificates/LawMissingArcCounterexample2.lean`](certificates/LawMissingArcCounterexample2.lean), original unmodified source. Theorems:
- `LawMissingArc2.source_hypothesis` establishes actual modular sum hypothesis and cardinality product.
- `LawMissingArc2.affine_injective_finite` checks all finite units and translations.
- `LawMissingArc2.finite_no_lift` exhausts the unique possible preimages inside [0,7].
- `LawMissingArc2.no_sum_system_lift` derives from arbitrary finite natural factors having the indicated images that their integer sumset cannot equal [0,7]. This is stronger than excluding ordinary direct sum systems.

The standalone certificate pins Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 (not the larger repository's different Lean toolchain). A separate AI research agent replayed the exact source successfully on a distinct authorized machine. See EVIDENCE.md and the exact audit log. No `sorry`, `admit`, custom axioms, or `native_decide`. The first successful strict build was the independent replay, not a claimed second author build.

To reproduce with a pre-existing authorized pinned cache and sufficient memory, set LEAN to absolute binary, MATHLIB_PACKAGES to pinned packages directory and LEAN_MEMORY_MIB to the safely admitted host cap, then run `bash certificates/verify.sh`. This does not install or download dependencies. Source and log hashes are in SHA256SUMS. Scope and novelty limitations in EVIDENCE.md.
