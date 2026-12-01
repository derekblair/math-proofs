# General one-sided dressing for protected alternating circuits

This gives an exact two-block interaction criterion beyond shared rank-one contacts, and rules out using undressed kernel pairing as either a necessary or sufficient test. There is no existence claim for Sheehan and no claim that suitable atom pairs always occur.

Suppose vertex-disjoint protected admissible alternating circuits are organized into two groups. Ground a chord per atom to delete the persistent atom constants. The full grounded binary crossing Laplacian has symmetric block form [[A,M],[Mᵀ,D]]. The difference remains the disjoint union of the selected atoms. By the chord nullity identity, the replacement is Hamiltonian iff this grounded matrix is nonsingular. For just two splitting atoms, the two diagonal blocks each have one-dimensional kernel. The calculation below does not require that hypothesis.

Choose coordinates on the first grounded space splitting a complement of ker A and the radical itself. The restriction A₀ to the complement is nonsingular: a vector orthogonal to the complement is automatically orthogonal to the radical as well, hence in the radical and zero. Write H and W for the rows of M in the complement and radical coordinates, using that congruence transformation. Eliminating A₀ reduces the grounded system to [[0,W],[Wᵀ,C]] with C=D+HᵀA₀⁻¹H. Thus the two-block matrix is nonsingular iff W has full row rank and the restriction of C as a bilinear form to ker W is nonsingular.

Proof of the last equivalence: lack of full rank produces a nonzero vector in ker Wᵀ supported in the first radical block. If W has full rank, choose a section of W and split the second space into it and ker W. The first radical plus the section gives an invertible block [[0,I],[I,C_section]], whose inverse [[C_section,I],[I,0]] has zero in its section–section block. The remaining coordinates couple only to the section, so elimination adds zero to their existing C-restriction. This proof only needs one initially invertible complement, avoiding a simultaneous bulk-invertibility assumption. In particular, with one-dimensional radical of A, the test is a nonzero covector W and nonsingularity on its hyperplane.

## Exact separated quartic fixtures against bare defect pairing

In each example H is the numeric red cycle on 0,…,19, protecting (19,0). The blue components are two odd cycles of lengths 3 and 7 on even-indexed vertices, and one blue 10-cycle on odd-indexed vertices. Each of the four-chord atoms has connected alternating difference and splits the red Hamilton cycle into two replacement cycles when applied alone. Ground the last displayed chord in each atom. Report integer masks for normalized kernels, with bit i at chord index i.

**Bare pairing zero, union rescues.** Blue circuits (2,12,4), (8,14,10,16,0,6,18), (13,15,3,7,1,17,5,9,11,19).
* A=[(13,15),(2,12),(3,7),(8,14)], red cut starts [2,7,12,14].
* B=[(1,17),(5,9),(10,16),(0,6)], red cut starts [0,5,9,16].
* The two kernel masks are 4 and 4, and their undressed cross pairing is 0. The output component counts are (2,2,1).
* The one-sided dress gives W=(0,1,0), C=I₃; its restriction is I₂.

**Bare pairing one, union fails.** Blue circuits (10,12,8), (0,4,2,14,6,16,18), (5,9,1,11,7,13,3,17,15,19).
* A=[(5,9),(10,12),(1,11),(0,4)], red cut starts [0,4,9,11].
* B=[(7,13),(2,14),(3,17),(6,16)], red cut starts [2,6,13,16].
* The two kernel masks are 1 and 1, and their undressed cross pairing is 1. The output component counts are (2,2,2).
* The one-sided dress gives W=(1,0,0), C=[[1,1,1],[1,1,0],[1,0,0]]; its restriction is diag(1,0).

The dressed matrices above were also evaluated independently in JavaScript. Lean 4.34.1 `sheehan-general-dressed-interaction-2026-12-01.lean` directly kernel-checks the literal graph geometry, output degrees/connected components, individual normalized binary kernels, and bare pairings. Last terminal chunk 5f56ed exit 0. Geometry axiom-free, kernel/count conjunctions use propext only, no sorry or native_decide. The general matrix proof is written, not Lean formalized. No novelty priority assertion.

## Exact defect count

The nonsingularity test extends to total nullity. After eliminating the first invertible complement, a second coordinate v must lie in ker W, and the first equation for its partner u is Wᵀu=Cv. This is solvable exactly when Cv is in im Wᵀ=(ker W)⊥, i.e. v is in the radical of the restricted form. Each such v has an affine fiber with direction ker Wᵀ. Therefore the total nullity is dim ker Wᵀ plus the nullity of C restricted to ker W. The full replacement component count is one plus their sum.

Independent replay: `node dressed-interaction-replay.js` checks exact kernel cardinalities on 4,000 symmetric block fixtures (2,282 singular; 1,718 nonsingular) by literal Boolean vector enumeration. The finite graph witnesses use Lean `DressedInteraction.lean`. The general nullity identity remains a prose proof.
