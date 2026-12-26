# Stability at the sharp signless Laplacian bound and a sparse-half consequence

**Theorem.** Write k=7/50. For each ε>0 there exists δ>0 such that
every finite triangle-free graph G of order N with q_min(G)/N≥k−δ
is within εN² edge edits of a balanced blowup of the Higman–Sims
graph. Here balanced means part sizes differ by at most one.
Consequently there is an absolute δ₀>0 such that every triangle-free
graph in the band q_min(G)/N≥k−δ₀ satisfies Erdős's sparse-half
bound, without any regularity or symmetry assumption.

This is a written qualitative proof invoking the exact certificate
in [Cai–Chen–Zhang, arXiv:2610.14503v1](https://arxiv.org/html/2610.14503v1)
and the [nonedge flag rank witness](HIGMAN-SIMS-EQUALITY.md).
No numerical δ, Lean verification, independent review, priority
claim, or implication for the full density range is asserted.

## 1. Near equality forces near regularity

Consider a sequence with q_min(G)/N→k. A bounded-order subsequence
reduces to exact equality, already classified. Hence work along
N→∞, using o(1) for errors along the sequence. Set q=q_min(G)/N,
a_x=deg(x)/N, and T=Q/N−qI, which is positive semidefinite.
Use inner product ⟨f,g⟩=N⁻¹ fᵀg on vertex vectors.

In the preprint's notation, the matrix F+(k−q)D is positive
semidefinite, with entries E_{x,y} A_xy ⟨U_i^{xy},T U_j^{xy}⟩.
Also trace(BF)≤0 and all entries of the test columns are uniformly
bounded. Since B is fixed positive definite, each diagonal entry
of F+(k−q)D is O(k−q): bound its trace by
trace(B(F+(k−q)D))/λ_min(B) ≤ (k−q) trace(BD)/λ_min(B).

Every a_x≥q by testing the coordinate vector at x. Thus
T1=2a−q≥q pointwise. The vector
U₁^{xy}=(a_x−a_y)(A_:x+A_:y) has constant sign. For q bounded
away from zero, its PSD Cauchy–Schwarz inequality against 1 gives

    ⟨U₁,TU₁⟩ ≥ |⟨U₁,T1⟩|²/⟨1,T1⟩ ≥ 2q⁴(a_x−a_y)²,

using |⟨U₁,T1⟩|≥q(a_x+a_y)|a_x−a_y| and
0<⟨1,T1⟩≤2. Therefore E_{x,y}A_xy(a_x−a_y)²=o(1).

There cannot be a cut with both sides of size ≥γN for some
fixed γ>0 and with o(N²) crossing edges. If S is one of its sides,
discard o(N) vertices of S that have more than o(N) neighbors
outside S, using Markov's inequality with the square root of the
crossing-edge density as threshold (and a vanishing positive
margin). Each remaining vertex of S' has o(N) neighbors outside
S', uniformly. Pad a least signless eigenvector of G[S'] by zeros.
The extra diagonal contribution is o(N), so the spectral theorem
gives q≤k|S'|/N+o(1)≤k(1−γ)+o(1), a contradiction.

If the empirical degrees failed to concentrate around their
mean α, a subsequential degree distribution would have two
separated positive-mass ranges, with a fixed interval between
them. Integrating the edge density across degree-threshold cuts
over that interval is at most E A_xy |a_x−a_y|=o(1), by the
previous squared bound and Cauchy–Schwarz. One threshold yields
a prohibited macroscopic sparse cut. Thus E(a_x−α)²=o(1).
Discard the o(N) degree outliers, using a vanishing threshold
larger than the square root of their mean-square deviation.
The induced graph H has all degrees α+o(1) after normalization
by its own order, uniformly. Restricting the original signless
matrix and losing at most the number of discarded vertices on
its diagonal shows q_min(H)≥q_min(G)−o(N).
Thus H still has normalized q approaching k. From here write
n=|V(H)| and M=A(H)/n.

## 2. Only boundedly many adjacency modes have asymptotic square mass

Let β=max degree(H)/n and ρ=max_x |a_x−β|=o(1), with a now
normalized by n. The columns U₁,U₂,U₄ are uniformly O(ρ).
Replacing Q/n by M+βI in the tested averages costs O(ρ), as
the operator norm of the difference is at most ρ and the
columns have bounded entries. For a unit eigenvector φ of M
with eigenvalue t, its ordered-edge energy satisfies

    Σ_{xy ordered edge}(φ(x)−φ(y))²=2n(β−t+O(ρ)),

uniformly over eigenvectors, by the exact Laplacian quadratic
form and the uniform degree bound. Therefore the same expansion
as in [the regular calculation](CAYLEY-SPECTRAL-RIGIDITY.md)
gives, with r=1/50 and
p(t)=[1,t+2/25] B_{0,3} [1,t+2/25]ᵀ>0,

    Σ_t W(t)(β+t−k) ≤ O(ρ),
      W(t)=t²(β−t)(t−r)² p(t) ≥ 0.

The error in the edge energy sums to O(ρ) because each
eigenvalue's squared weight is bounded by a constant times t²,
and Σ t²=E a≤1/2. Here β−t≥0 for all adjacency eigenvalues.
By the variational characterization of eigenvalues,
β+λ_min(M) differs from q_min(H)/n by at most ρ.
Hence Σ W(t)(t−λ_min)=o(1).

Write α=E a and s=λ_max(M)≥α by the constant-vector Rayleigh
quotient. Triangle-freeness gives 0=Σ t³ ≥ s³+λ_min(α−s²),
so −λ_min≥α². Also α≥ q_min(H)/n≥0.13 eventually.
On |t|<0.01, the coefficient W(t)(t−λ_min)/t² is uniformly
bounded below by a positive constant, since β≥0.13,
r=0.02, −λ_min≥0.0169 and p is positive on a fixed compact
interval. Thus

    Σ_{|t|<0.01} t²=o(1).

There are at most 5,000 others by the square sum bound. The
least adjacency eigenvalue is among these others.

## 3. Finite spectral embedding yields an exact Boolean limit

Pass to a subsequence fixing the number m of retained eigenvectors,
listing a least eigenvector first. For a vertex v form its point
X_v in R^m with coordinates √n times the entries of those unit
eigenvectors. Every coordinate has absolute value at most 100:
for |t|≥0.01, the eigenvector equation at v gives
|t φ(v)|≤√deg(v)/n. Along a subsequence the empirical measures
μ_i of X_v converge weakly to a probability μ on the compact cube
[−100,100]^m, and the m marked eigenvalues converge.

The kernels K_i(x,y)=Σ_j t_{ij} x_j y_j converge uniformly
to a continuous symmetric K. For independent uniform vertices u,v,
E |A_uv−K_i(X_u,X_v)|²=o(1) by the discarded spectral square sum.
It follows that K takes only 0 and 1 on supp(μ)²: the integral
of the continuous squared distance to {0,1} tends to zero, and
the product of the limiting measures has full support there.
Triangle density is zero by replacing the three adjacency
factors one at a time, using the bounded kernels and the L¹
error, then passing to the limit on product measures.
Vertex degrees converge to the same constant α_* on the support:
the degree functions of K_i converge uniformly by convergence
of coordinate means and eigenvalues, and their squared difference
from the empirical graph degrees is bounded by the L² error.
The coordinate functions on the limit support are orthonormal by
convergence of second moments, so the nonzero eigenvalues of the
limit kernel are exactly the marked limits. Its least eigenvalue
is the limit of the first one. Therefore its degree plus that
least eigenvalue is k.

The support has finitely many different rows of K. By uniform
continuity, sufficiently close points have rows that differ
by less than 1/2 everywhere, so their Boolean rows are identical.
A finite cover of the compact support proves the assertion.
These twin classes are relatively open and closed in the support
and each has positive weight. Between classes the kernel is
constant by symmetry. Diagonal blocks are zero, since an all-one
block of positive weight would give positive triangle density.
Thus the limit is a finite weighted triangle-free graph.

## 4. The weighted limit is exactly the balanced Higman–Sims blowup

Blow up the weighted quotient by positive integer class sizes
with normalized sizes converging to its weights. The normalized
signless spectra converge to that of the weighted quotient
together with the diagonal class degrees: on class-constant
vectors, in the orthonormal class basis, adjacency entry ab is
the base edge indicator times √(w_a w_b) in the limit. On
each intra-class orthogonal space, adjacency is zero and the
signless action is the class degree. Therefore the approximants'
least normalized signless eigenvalue tends to k.

For these approximants −(k−q) trace(BD)≤trace(BF)≤0 uniformly,
so the flag-square sum in the preprint tends to zero. All
conditional flag probabilities are polynomials in the finitely
many class weights. For each ordered pair of nonadjacent classes,
including coincident classes, its root probability in the
limit is strictly positive. The associated frame p is therefore
in the nonedge-root kernel found in the equality argument.
Coincident classes may also contain distinct twins; the rooted
flag law is identical as adjacency between positions depends
only on classes.

The same three basis vectors pin both degree and codegree.
In fact the linear functional for δ²−(11/50)δ, where δ is the
first root's degree, vanishes on the basis: use the expectation
of the proportion of pairs among the three additional positions
that are adjacent to the first root, minus 11/50 times the expected
single-position proportion. Thus each class degree is either
zero or 11/50, and it cannot be zero since the limiting degree
plus least adjacency eigenvalue is k>0. The already derived
codegree functional then gives 3/50 or 11/50 on nonedges.
The latter means identical rows because all class weights
are positive, so it occurs only for the same twin class.
The weighted row sum of the squared kernel gives for each
class weight w,

    w (11/50) + (1−11/50−w)(3/50) = (11/50)².

It forces w=1/100. Thus the base graph is srg(100,22,0,6),
hence Higman–Sims by the cited uniqueness theorem.

## 5. Transfer to edits and an actual half

The finitely many compact twin classes of the support have positive
pairwise distances. Choose disjoint sufficiently small open
neighborhoods of them in the ambient cube with boundaries
disjoint from the support. Their limiting weights are 1/100.
For pairs of points in these neighborhoods, K_i is uniformly
within 1/3 of the prescribed zero or one for the pair of classes,
by uniform continuity and uniform convergence. If a graph edge
or nonedge disagrees there, its contribution to the squared
adjacency error is at least 4/9. Thus only o(n²) pairs disagree,
and the stray o(n) vertices cost at most o(n²) more edits.
Every class has n/100+o(n) vertices. Relabeling o(n) vertices
balances the sizes to the nearest integers, at cost o(n²).
Restoring the previously trimmed vertices costs the same order.

This proves the claimed stability by contradiction on any
sequence that stays a fixed edit distance away. The bounded-order
case follows from exact equality. To see the sparse-half consequence,
[Hafner, Definition 2 and Remark 4](https://www.math.auckland.ac.nz/~hafner/his.pdf#page=6)
give a 50-vertex Hoffman–Singleton half of Higman–Sims with
175 edges. In a rounded balanced blowup those 50 classes have
N/2+O(1) vertices and span (175/10000)N²+O(N) edges.
Adjust to floor(N/2), then account for o(N²) edits. The strict
margin 175/10000<1/50 gives a sparse half eventually in every
near-equality sequence of unbounded order. For bounded order,
exact equality already has such a half. Thus a positive
uniform threshold δ₀ exists.

Run `node check-hs-stability-fixtures.mjs` for a separate exact
reconstruction of Hafner's graph from modular equations:
it checks all 10,000 ordered codegrees, the 175-edge half,
and 1,401 rounded balanced blowups. The replay is not a check
of the analytic compactness argument or the original flag certificate.
