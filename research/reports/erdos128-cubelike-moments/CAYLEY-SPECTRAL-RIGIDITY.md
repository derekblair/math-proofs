# Rigidity at 7/50 and a uniform spectral gap for abelian Cayley graphs

This is a written consequence of the explicit matrix certificate in
[Cai–Chen–Zhang, arXiv:2610.14503v1](https://arxiv.org/html/2610.14503v1).
It is not an independent check of that certificate, a Lean proof, or
a proof of the full sparse-half conjecture. Initial literature searches
did not locate these exact conclusions; no priority claim.

## Equality forces regularity and the Higman–Sims normalized spectrum

Let G be a finite triangle-free graph of order N, and suppose
its least signless Laplacian eigenvalue is 7N/50. It is connected:
any component of smaller order has least signless eigenvalue
at most 7 times its own order divided by 50. In the notation of
Cai–Chen–Zhang, Lemmas 8–10 give a fixed positive definite matrix B
with trace(B F)≤0. At equality Q/N−(7/50)I is positive semidefinite,
so F is positive semidefinite by (30). Positive definiteness of B
implies F=0. In particular each one of the five test columns for
every ordered edge lies in the minimum eigenspace; the diagonal
entry is a sum of nonnegative edge contributions.

Apply this to U₁ in (27). If adjacent x,y have unequal degrees,
then U₁ is a nonzero vector of constant sign, being a nonzero scalar
times the sum of two nonnegative adjacency columns. It cannot lie
in the minimum eigenspace: connectedness makes the signless
Laplacian irreducible, so its top eigenvector is strictly positive,
and the extreme eigenvalues are distinct (the matrix has a nonzero
off-diagonal entry). Therefore all edges have equal endpoint degrees,
and G is regular.

Write α=d/N, M=A/N, and λ for the least eigenvalue of M. In a regular
graph U₁,U₂,U₄ vanish, and U₀=(M−r)(A_:x−A_:y) and U₃=(M+2/25)U₀,
where r=1/50. Let

    p(t) = B₀₀ + 2 B₀₃(t+2/25) + B₃₃(t+2/25)².

This is positive on the real line because the corresponding principal
submatrix of B is positive definite. On any finite regular triangle-free
graph, expanding trace(B F) in an orthonormal eigenbasis yields

    Σ_t t²(α−t)(t−r)² p(t) (α+t−7/50) ≤ 0,

counting eigenvalues with multiplicity. To see the weight, for a unit
real eigenvector φ of M with eigenvalue t,
Σ_{xy ordered edge}(φ(x)−φ(y))²=2N(α−t).
The column difference A_:x−A_:y contributes N t times the eigenvector
coordinate difference. These powers of N cancel the normalization
in (30), leaving a common factor 2. Thus the inequality is exactly
the regular restriction of the preprint's certificate.

At equality λ=7/50−α, each term is nonnegative, so every eigenvalue
is in {α,r,λ,0}. In the connected case α has multiplicity one.
The degree α is nonzero and λ<0 since A has trace zero and a
positive top eigenvalue. Apply the polynomial x(x−r)(x−λ) to M.
It vanishes on the nonprincipal eigenspaces. Comparing diagonal entries,
using diag(M³)=0, diag(M²)=α/N, and diag(M)=0, gives

    (α−r)(α−λ) = −(r+λ).

Substitution of λ produces 2α²−(59/50)α+407/2500=0,
with roots 11/50 and 37/100. Now trace(M²)=α and trace(M³)=0
determine the multiplicities of r and λ. At α=37/100 these
are 148/5 and 481/115, impossible. At α=11/50 they are
77 and 22. Consequently equality requires

    normalized spectrum (11/50)^1, (1/50)^77, (−2/25)^22, 0^(N−100).

In particular 50 divides N since the degree is 11N/50.
This argument does not establish that every equality graph is
a balanced blowup of the Higman–Sims graph.

## A uniform improvement when the abelian group order is not divisible by 50

**Theorem.** There is an absolute η>0 such that every triangle-free Cayley
graph on a finite abelian group of order not divisible by 50 has
least normalized signless Laplacian eigenvalue at most 7/50−η.
This includes finite abelian 2-groups of unbounded exponent.
The argument is qualitative; it does not give a useful explicit η.

Suppose a sequence of such graphs has α_i+λ_i→7/50. For large i,
α_i≥13/100 as λ_i≤0. Trace(M_i³)=0 and trace(M_i²)=α_i give
−λ_i≥α_i²/(1−α_i)≥169/10000 by retaining the principal α_i term
in the cube sum and bounding every other t³ below by λ_i t².
Also α_i≤1/2 by triangle-freeness. Put
W_i(t)=t²(α_i−t)(t−1/50)²p(t). The displayed certificate gives

    Σ_t W_i(t)(t−λ_i) ≤ (7/50−α_i−λ_i) Σ_t W_i(t).

The right side tends to zero because Σ_t W_i(t) is uniformly
bounded by a fixed constant times Σ_t t²=α_i. On |t|<1/100
the left coefficient multiplying t² is bounded below by a fixed
positive constant: α_i−t≥0.12, |t−r|≥0.01,
t−λ_i≥0.0069, and p has positive minimum on [−1/2,1/2].
Thus the sum of squared eigenvalues of absolute value smaller
than 1/100 tends to zero.

For the connection-set indicator f_i on the abelian group G_i,
these eigenvalues are precisely the normalized Fourier coefficients.
There are at most 5,000 coefficients with absolute value at least
1/100 since Σ|f̂_i|²=α_i≤1/2. Pass to a subsequence fixing the count
m, listing the trivial character first and one least character second.
After passing again, each of the m corresponding coefficients converges.
Let φ_i:G_i→T^m record these m characters, and μ_i be the uniform
measure on its finite image. The truncated Fourier polynomial P_i in
the coordinate characters satisfies

    ||f_i−P_i∘φ_i||₂ → 0.

### Compact marked quotient, with divisibility retained

For each v∈Z^m, pass diagonally so whether its character relation
holds in the i-th finite image is eventually constant. The relations
that eventually hold form a subgroup R of Z^m. Put L=Z^m/R and let
H be its compact dual, realized as the subgroup of T^m annihilating R.
The Fourier character integrals of μ_i converge to those of Haar
measure on H: each integral is 1 when the relation holds and 0
otherwise. Density of trigonometric polynomials gives weak convergence.

The polynomials P_i converge uniformly on T^m to a continuous P.
The integral of squared distance from {0,1} tends to zero, since
f_i is Boolean and the truncation error in L² tends to zero.
Hence P is Boolean everywhere on H by full support of Haar measure.
It is constant on each connected component. By the structure theorem
for finitely generated abelian groups, the component group Q of H
is finite and dual to the torsion subgroup F of L. Choose a lattice
representative for each member of F. The finitely many addition and
distinctness relations between them hold eventually in the character
groups of G_i. Thus F embeds in those character groups for all large i,
and |Q|=|F| divides |G_i| there. In particular 50 does not divide |Q|.

The sum-free identity passes to the limit: substitute P_i∘φ_i for
f_i in E[f_i(x)f_i(y)f_i(x+y)], using the L¹ error and the uniform
bounds on the polynomials, then use weak convergence on the torus
for the resulting continuous integrand and its product measure.
The result is zero. Symmetry under inversion also passes to the
limit (each truncated Fourier polynomial uses inverse characters
with equal real coefficients). Therefore the Boolean function induced
on Q is an inverse-closed sum-free connection set, excluding identity
as soon as the triangle expression is zero on this finite group.

Its density is lim α_i. The m marked coordinate characters remain
pairwise distinct on H, since distinctness was present on every
finite image. Each limiting coefficient has absolute value at least
1/100, so each such character must be trivial on the identity
component (the integral of a nontrivial character over it is zero).
They therefore descend to distinct characters of Q, and all unlisted
coefficients there are zero. In particular the least coefficient is
lim λ_i, witnessed by the second marked character. The limiting
finite Cayley graph attains α+λ=7/50, contradicting the equality
divisibility condition. This proves the uniform gap.

The proof uses a fixed threshold and ordinary character compactness;
it does not assume a bounded group exponent or an unproved spectral
gap between large modes. It is separate from rounding an eigenvector
to an actual sparse half.

## Exact replay

Run `node check-cayley-spectral-rigidity.mjs`. On 15 integer-spectrum
fixtures (complete bipartite, Petersen and Clebsch graphs and their
blowups), the replay checks the edge-to-spectrum expansion term by
term for the two squared columns with B replaced by identity for the
algebraic test. It also verifies the two equality polynomial roots
and multiplicities. This is not a replay of the original certificate
or its sign inequality, which uses the published B.
