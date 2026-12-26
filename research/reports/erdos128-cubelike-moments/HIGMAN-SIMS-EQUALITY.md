# Exact equality for the 7/50 spectral bound, and a uniform abelian gap

**Theorem.** Every finite triangle-free graph attaining the Cai–Chen–Zhang
least signless Laplacian bound 7N/50 is a balanced blowup of the
Higman–Sims graph. Conversely each such blowup attains equality.
In particular there is a single η>0 such that every triangle-free
Cayley graph on any finite abelian group satisfies
q_min/N ≤ 7/50−η.

This is a written consequence of the [Cai–Chen–Zhang preprint's exact
certificate](https://arxiv.org/html/2610.14503v1), not an independent
formalization of that certificate. It uses one new exact modular rank
check. No Lean verification, numerical value for η, sparse-half
conclusion, or priority claim.

## The nonedge-root equality constraint

By [spectral rigidity](CAYLEY-SPECTRAL-RIGIDITY.md), an equality graph
is connected and regular of degree d=11N/50, and trace(B F)=0 in the
preprint's notation. The sum-of-squares decomposition in its Lemmas
5, 9 and 10 now forces, for every ordered root sample r of type σ,

    V_σᵀ p(r) = 0,

where p(r) is the conditional vector of flag probabilities. Indeed
the corresponding contribution is a positive multiple of the
expectation of (V_σᵀ p)ᵀ (qI+X_σ)(V_σᵀ p), with qI+X_σ
positive definite. Every possible finite root sample has positive
probability, and all terms are nonnegative. This uses sampling
with replacement, including coincident roots, as in Lemma 5.

Take σ to be two ordered nonadjacent roots. The certificate's
[specified V_σ](https://github.com/Diudiutse/triangle-free-signless-laplacian/blob/main/programs/sigma_data.py)
has 57 rows and 54 columns. Its first row is identically zero,
and corresponds to the entirely empty flag: the generator starts
from the two roots and first adds vertices with empty neighborhoods,
retaining the first representative at each order. The accompanying
exact check selects 54 rows whose determinant is 19 modulo 1009
(in the specified row order); therefore rank is exactly 54:
the real kernel of V_σᵀ has dimension 3.

There are three explicit, independent vectors in this kernel:

1. The unit mass on the wholly empty flag, from the zero row.
2. The rooted flag probability vector in Higman–Sims with both roots
   the same vertex.
3. The rooted flag probability vector in Higman–Sims with two
   distinct nonadjacent roots.

The last two follow from Higman–Sims attaining equality and the
same certificate. Independence follows by applying the three
linear functionals total probability mass, degree of the first
root (normalized), and codegree of the roots (normalized). On
these vectors the triples are (1,0,0), (1,11/50,11/50),
and (1,11/50,3/50).

For the three additional sampled positions of each flag, let u
be the count adjacent to both roots and v the count adjacent
to the first root. The linear functional with coefficients

    u(u−1)/6 − (7/25)u/3 + (3/50)v/3

has expected value c²−(7/25)c+(3/50)δ, where c is normalized
codegree and δ normalized degree of the first root. This is
because the three samples are independent, even if some are
the same vertices. It vanishes on each of the three basis
vectors of the kernel: on the first trivially and on the last
two since δ=11/50 and c∈{3/50,11/50}. Therefore every ordered
nonedge root in an equality graph satisfies

    (c−3/50)(c−11/50)=0.

No inequality from a fitted floating-point nullspace is needed.

## Twin quotient and equality

Codegree d between two vertices is equivalent to identical open
neighborhoods. Partition the vertex set into these twin classes.
Each class is independent; between any two classes there are
either all cross edges or none. Fix a vertex with class size m.
Its adjacent vertices have codegree zero, its m twins (including
the vertex itself) have codegree d, and every other vertex has
codegree μ=3N/50. The row sum of A² is d², hence

    m d + (N−d−m)μ = d².

This gives m=N/100, independent of vertex. The 100-vertex quotient
has degree 22, is triangle-free, and all distinct nonadjacent pairs
have 6 common neighbors. By [Brouwer's uniqueness theorem](https://ir.cwi.nl/pub/2554/2554D.pdf),
it is the Higman–Sims graph. The converse follows by scaling its
adjacency eigenvalues by the blowup size, adding only zero modes;
the least normalized signless Laplacian eigenvalue stays 7/50.

## No abelian equality, even after blowup

If an abelian Cayley graph attained equality, translation would
preserve the twin relation. Its twin classes are the cosets of
the class of zero (the period subgroup of its connection set),
so the quotient would be an abelian Cayley realization of a
(100,22,0,6) strongly regular graph. The following elementary
argument rules that out.

Suppose a symmetric sum-free set S of size 22 gives such a graph
on an abelian group G of order 100. Its nonprincipal eigenvalues
are 2 and −8, so every normalized or unnormalized character sum
is rational. Galois automorphisms raise character values to every
unit power modulo the group exponent; Fourier inversion implies
S is invariant under all those unit powers. In particular S
contains no odd-order element x: there is a unit modulo the group
exponent congruent to 2 modulo the order of x, and then
x,x,2x would violate sum-freeness.

Write G=P₂×P₅ with orders 4 and 25. If P₅ is cyclic, connectedness
requires a generator whose projection has order 25. Its unit
orbit has size at least 20 and can fit in 22 only if its P₂
coordinate has order two (order four gives 40; order one
was excluded). This orbit uses 20 generators, and the remaining
two have P₅ coordinate zero, since every nonzero P₅ orbit
has size at least four. Evaluate at a character trivial on P₂
and of order five on P₅: the orbit of 20 contributes −5 and
the two other generators contribute 2. The resulting eigenvalue
−3 is forbidden.

If P₅ is F₅², the nonzero elements of each line in P₅ enter as
an entire four-element block at each fixed P₂ coordinate, by
units chosen to fix P₂. At most three generators have P₅
coordinate zero; degree 22 thus forces exactly two there
and five line blocks. For any nontrivial character of P₅,
its kernel is one of the six lines. Let m_L count the blocks
belonging to that line. Its eigenvalue, extending trivially
on P₂, is 2 + 4m_L − (5−m_L)=−3+5m_L. The allowed values
2 and −8 force m_L=1. Applying this to all six lines would
require six blocks, not five. This contradiction exhausts the
two abelian Sylow-5 possibilities.

Finally, the [bounded-mode compactness argument](CAYLEY-SPECTRAL-RIGIDITY.md)
takes any sequence of abelian Cayley graphs approaching 7/50 to
an exact finite abelian Cayley equality graph. Its extra order
divisibility observation was only used to contradict equality in
that earlier theorem. The new obstruction rules out the limiting
graph without any assumption on its order, giving a uniform η>0
over all finite abelian groups.

## Exact rank replay

Run `node check-higman-sims-equality-rank.mjs`. It checks the
modular rank witness on the included residues of the upstream
matrix. To verify the provenance of the residues as well, pass
the upstream `sigma_data.py` as a **text file**. The optional
path checks the known Git blob SHA and statically parses only the
two-nonedge-root V matrix. It never imports or executes external
Python or deserializes pickles.
