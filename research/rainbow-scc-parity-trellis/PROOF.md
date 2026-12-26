# Affine parity rank in the rainbow assignment determinant oracle

A residual query after some fixed colors and directed edges has k rows,
k columns, and k remaining colors. It need not have equal row and column
label sets, and some directed arcs may have been forbidden independently.
The target is a perfect assignment using each remaining color once. Let
p(M) in F_2^k be the vector of color multiplicities modulo two. Since a
perfect assignment has exactly k edges, p(M)=t=(1,...,1) if and only if all
colors appear precisely once.

## 1. Compute the exact affine hull of attainable parity masks

Find an ordinary perfect matching M0, or reject if none exists. Contract
its matching pairs into k vertices, indexing vertex i by original row i, and
turn allowed entry (i,j) into arc i→w where j=M0(w). Retain only arcs whose
endpoints lie in the same strong component. Such an arc either is a matching
loop, or lies on a simple directed cycle and can enter a perfect matching
by flipping that cycle; conversely each perfect matching maps to a
permutation and uses only arcs on directed cycles. Thus pruning never
changes the determinant, including its individual nonzero monomials.
Matching loops remain allowed and represent unchanged rows.

Label arc i→w by the F_2^k vector e_c(i,M0(w))+e_c(i,M0(i)), the new color
plus the color of the deleted matched edge in row i. A matching loop has
label zero. A directed simple cycle has label equal to the toggle in
p(M) obtained by replacing its rows' M0 columns by the corresponding arc
columns; columns of the cycle are permuted and the remaining rows keep
M0. Conversely the directed permutation of any matching relative to M0
decomposes into disjoint directed cycles with this exact net toggle.

Let B be the endpoint incidence matrix over F_2 (each nonloop column is
the XOR of its endpoint unit vectors; loops have zero column). Let C
be the matrix of arc toggle labels. Then L=C(ker B) is exactly the span
of the directed cycle labels. For this equality, strongly connected
components suffice: an element of the binary incidence kernel decomposes
into undirected closed cycles, allowing each arc to be traversed either
way. Assign coefficients ±1 by travel direction to lift this to a
signed integer circulation. Each retained arc lies on a directed cycle,
so summing an appropriate directed cycle for each arc produces a
positive integer circulation on the full support. Adding a sufficiently
large even multiple to the signed lift gives a nonnegative integer
circulation with the same binary reduction. Decomposing that circulation
into directed cycles proves the converse. This yields exactly the affine
hull p(M0)+L of attainable parity masks, not their possibly non-affine set.

Obtain a basis of L by Gaussian elimination, carrying color labels
along with endpoint column elimination and recording transported labels
when an incidence column reduces to zero. Loops give zero-color
generators. Write r=dim L. Test t in p(M0)+L; failure rejects a query
deterministically. Compute a set I of r pivot color coordinates;
restriction to I is injective on L and on p(M0)+L. These are literal
color coordinates, not new hashed labels. Distinct original parity vectors
in this affine hull are distinguished even though signs will only be
placed on entries whose colors belong to I.

## 2. Same weighted polynomial with 2^r determinant evaluations

Over an odd prime field put a private variable x_ij on each allowed
arc. For s in F_2^I let A_s multiply entries of colors c in I by (-1)^s_c.
The parity projection is

    2^(-r) sum_s (-1)^(s·t_I) det(A_s).

Orthogonality makes the coefficient multiplier on a permutation 1 if
p(M)_I=t_I and 0 otherwise. Having checked affine membership, this is
equivalent to p(M)=t. Distinct permutations have different private
monomials, so the above is exactly the formal signed rainbow-assignment
polynomial from the uncompressed oracle. This includes negative instances
that pass the deterministic affine prefilter. Substitute the same
independently drawn private values throughout a trial. With prefix
degree k, the false-negative rate is at most k/field-size by
Schwartz–Zippel, and there are no false positives. For general input
take a polynomial-size odd prime field of size greater than 2k.
The reference uses the fixed prime 1,000,003 only for finite tests.

Work per trial is 2^r times a polynomial, with polynomial working space.
For the all-root canonical listing, replace the O*(2^k) per-query
bound by O*(2^r), including polynomial prescreening, and reuse the fresh
adaptive error allocation. No improvement in the universal worst-case
base follows: for the full symmetric near-factorization graph with
odd n≡1 mod 4 (n≥5), r=n−1, as proved next.

## 3. Obstruction for complete near-factorizations

An annihilator a of L labels color c by a_c. The arc toggle functional
annihilates ker B exactly if it is an endpoint potential on the
contracted support. Restoring the color of the matched edge in each row,
this is equivalent to a_c(i,j)=x_i+y_j on the allowed incidence graph,
with separate row and column potentials. In the full symmetric complete
graph j≠i, restoration and symmetry force x_i+y_i to be a single
constant K. Thus the color-functional space consists of constants plus
color-constant cuts a_c(i,j)=f(i)+f(j). The two subspaces are disjoint
except at zero because a nonzero constant edge label is not a cut in a
graph with triangles.

Each color misses a unique vertex w; sum its (n−1)/2 edges' cut labels.
Writing F=sum_v f(v), this gives ((n−1)/2 mod 2)a_c=F+f(w). When n≡1
mod 4, all f(w) must coincide and only the zero cut occurs. Hence the
annihilator has dimension one, r=n−1. When n≡3 mod 4, let d be the
dimension of the color-constant cut space. Using a basis of cut labels,
define the vector g(v)=(f_1(v)+F_1,...,f_d(v)+F_d). For each i≠j,
g(i)+g(j)=g(w) where w is the missing vertex of color c(i,j).
For any fixed i, j→w permutes vertices other than i. Therefore translation
by g(i) preserves the multiset of g labels with g(i) removed. Translation
sends g(i) to zero, so the original multiset augmented by one zero is
translation-invariant by each g(i). These g(i) span F_2^d: a functional
annihilating them would give a constant combination of the f potentials
and hence a zero combination of the independent cuts. All 2^d classes
therefore occur in the augmented multiset equally often, and 2^d divides
n+1. This proves r=n−1−d≥n−1−log₂(n+1). The upper cut dimension is
attained by the binary additive one-factorization on an elementary
abelian group of order 2^d, deleting group zero: color i+j, missing
vertex i+j on the survivors. The d coordinate cuts are independent.
This is a limitation on affine parity compression, not an algorithm
lower bound for rainbow detection.

## 4. Rank zero and one, and a sharp rank-two countermodel

At r=0, if affine membership holds the ordinary matching M0 is already
rainbow. At r=1, if the target is not p(M0), some directed simple cycle
must have nonzero toggle, necessarily the requested difference. Recover
it deterministically by taking its pivot bit and searching for a walk
from (v,0) to (v,1) in the doubled vertex/bit digraph for each start v.
The resulting parity-odd closed walk decomposes into simple directed
cycles; keep one with odd bit, flip it, and verify the resulting rainbow
assignment. Thus the affine membership test is exact up to rank one.

Already rank two has false positives for the actual canonical listing
oracle. Use circular colors c(i,j)=4(i+j) mod 7 on surviving vertices
0..6 and retain undirected edges 02 03 04 05 06 13 14 24 25 26 35 45
46 56. Fix canonical prefix 0→5 of color 6, remove row 0, column 5,
and color 6, and require the final predecessor of 0 to be greater than
5. The attainable masks on colors 0..5 are exactly 12,18,33. Their
affine hull additionally contains 12 XOR 18 XOR 33=63, the desired mask,
but literal permutation replay proves 63 is not attained.

## 5. Scope and prior work

Algebraic determinant/color filters and group-valued matching are prior
techniques, not claims of novelty here. Compare [Björklund, Exact Covers
via Determinants](https://doi.org/10.4230/LIPIcs.STACS.2010.2447),
[Björklund et al., Narrow sieves for parameterized paths and packings](https://arxiv.org/abs/1007.1161),
and [Gupta et al., Parameterized Algorithms and Kernels for Rainbow
Matching](https://doi.org/10.4230/LIPIcs.MFCS.2017.71); their rainbow
matching result is about matching, not this complete near-factorization
2-factor listing task. The linear hull of perfect matchings and
deterministic single-parity matching are already known: see Lovász's
result as used in [El Maalouly, Steiner, Wulf, Exact Matching: Correct
Parity and FPT Parameterized by Independence Number](https://doi.org/10.4230/LIPIcs.ISAAC.2023.28),
Theorems 19–20. Group-labeled matching is explicitly treated in
[Exact Matching in Subexponential Time, v2](https://hexagonmath.org/pdf/2611.01193v2),
a recent conditional manuscript. The independently derived specialization
here is the exact compressed color-coordinate polynomial in the canonical
residual oracle, its full-factorization obstruction, and the finite
rank-two countermodel. No blanket novelty, priority, worst-case speedup,
or end-to-end formalization is asserted.
