# The square-root exponent and the transitive constants are sharp

Let k=7/50 and Δ=k−q_min/N. The square-root edit rate to
balanced Higman–Sims blowups cannot be improved in general.
In contrast, both constants in
[the vertex-transitive deletion bound](TRANSITIVE-HIGMAN-SIMS-STABILITY.md)
are attained along explicit near-extremal sequences. Written proof,
not Lean-verified or independently reviewed.

## Unbalanced blowups give the square-root obstruction

Let A be the 100-vertex Higman–Sims adjacency matrix and
P=(10I−5A+J)/50 its rank-22 projector onto the −8 eigenspace
E. Set z to be column 0 of 50P, so z takes values 11 once,
−4 on 22 vertices, and 1 on the other 77. In particular
Az=−8z and Σ z_i=0. Blow up class i to m+z_i vertices,
where m tends to infinity. This is triangle-free and has N=100m
vertices and class degrees 22m−8z_i. Any balanced Higman–Sims
blowup on the same vertices is 22m-regular. Since each edge
edit changes the degree ℓ¹ distance by at most two, its edit
distance from this graph is at least

    4 Σ_i (m+z_i)|z_i| = 704m−616.

This bound permits arbitrary vertex relabeling.

Nevertheless Δ=O(m⁻²). Here is the first-variation calculation
that makes the difference. Write p=1/100, ε=1/(100m),
w_i=p+εz_i. For real values u_i constant on each class, the
normalized signless Rayleigh quotient is

    Σ_{ij base edge} w_i w_j (u_i+u_j)² / Σ_i w_i u_i².

Subtract k times the denominator from the numerator. At ε=0
the resulting quadratic is p² uᵀ(A+8I)u. Its kernel is E
and it is bounded below by 10p² times squared norm on E⊥.
The term linear in ε on u∈E is
p⟨(A−8I)z,u²⟩=−16p⟨z,u²⟩, using Au=−8u and k=14p.

The Schur square of P is
P∘P=(6/125)I+(3/500)A+(1/2500)J, and consequently
(P∘P)z=0. In fact
||P diag(z)P||_F²=zᵀ(P∘P)z=0, so ⟨z,u²⟩=0 on E.
Thus the first variation vanishes on the entire minimum subspace.
For u=v+w with v∈E and w∈E⊥, the linear term is bounded in
absolute value by a fixed constant times
ε(||v||||w||+||w||²). Absorb the cross term into
the positive 10p²||w||² using the elementary quadratic
inequality; the remainder is O(ε²)||u||². The term of degree
two in ε also has this latter bound. Since the weighted
denominator is ≥(p/2)||u||² for large m, this proves a
lower bound k−O(ε²) on the class-constant spectrum.
On vectors of zero sum within each class the normalized
signless eigenvalues are the class degrees, tending to 22/100
and hence above k. Therefore Δ=O(m⁻²). It is positive, as
this irregular graph cannot attain equality. Its normalized
edit distance is Ω(1/m), so no bound O(Δ^a) for any a>1/2
can hold for all triangle-free graphs.

## Examples attaining the two transitive constants

In the balanced blowup with m vertices per class, number
the fiber positions 1 to m.

* Delete all lifted edges whose two fiber positions are equal.
  The adjacency of the remaining graph is A⊗(J_m−I_m), and
  the product of the two vertex-transitive actions is transitive.
  For m≥4 its degree is 22(m−1) and its least adjacency
  eigenvalue is −8(m−1), directly from the two spectra.
  Hence Δ=14/(100m) and |R|=1100m, attaining
  |R|/N²=(11/14)Δ.
* Fix a split into the two Hoffman–Singleton halves and delete
  only the equal-fiber lifts of edges *within* these halves.
  [Brouwer's split-stabilizer computation](https://aeb.win.tue.nl/graphs/Higman-Sims.html#)
  gives a single orbit on the 100 vertices for the stabilizer
  of this unordered split, so its product with the fiber
  permutations is transitive. The deleted graph is 7-regular.
  The sign of the halves is a least eigenvector of the intact
  blowup, since each base vertex has 7 same-half and 15
  opposite-half neighbors. Each deleted edge lies within a
  half, so the same sign is a top signless eigenvector of the
  deleted graph with eigenvalue 14. The lower variational
  bound for the difference is attained on this vector:
  q_min=14m−14. Thus Δ=14/(100m), |R|=350m, and
  |R|/N²=Δ/4.

Both graphs are triangle-free as subgraphs of a triangle-free
blowup, and the quotients are the same Higman–Sims base for
all sufficiently large m. The exact identities in the replay
use Hafner's modular construction and do not rely on floating
point eigensolvers.
