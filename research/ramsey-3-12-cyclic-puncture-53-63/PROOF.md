# No 53-vertex Ramsey witness by puncturing a cyclic parent of order 53–63

**Claim.** No induced 53-vertex subgraph of any triangle-free circulant
graph on 53 through 63 vertices has independence number at most 11.
In particular no vertex-transitive graph of order 53 witnesses
R(3,12) ≥ 54: the automorphism group of a vertex-transitive graph of
prime order 53 contains a 53-cycle by orbit–stabilizer and Cauchy's
theorem, so that graph is circulant. The known general interval
53 ≤ R(3,12) ≤ 59 is unchanged (Radziszowski, *Small Ramsey Numbers*,
revision 18, April 2026, Tables Ia/Ib:
https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1).
This is an independent structured search, not a priority claim.
[Primary circulant Ramsey search prior](https://arxiv.org/abs/2608.18769)
treats the circulant graphs themselves; a claim excluding unpunctured
order-53 circulants is not presented as new. The target of this packet
is the more general induced subgraph obtained by puncturing a larger
cyclic parent, which need no longer be circulant.
It is also unrelated to closing the order-53 Erdős #151 slice, which
has separate existing work in derekblair/math-proofs #132/#179.

## Two universal tests

Write C = Z/n, d for the degree of the parent G, and let D⊂C be
the proposed set of r=n−53 deletions. Every vertex of a triangle-free
graph has independent open neighborhood, so α(G[C\D])≤11 implies each
retained vertex lost at least d−11 neighbors. Summing along the cut gives
(n−r)(d−11)≤rd. Also every translate of any independent k-set W
must contain at least k−11 deleted points. Summing intersections over
all n translates gives kr≥n(k−11). The least k whose existence would
contradict this inequality is 1+floor(11n/(n−r)). The independence
search can find an independent k-set containing zero whenever any such
set exists, by translation.

It suffices to examine the triangle-free circulants maximal under
adjoining symmetric distance classes. Any graph being considered admits
such a completion, and supergraph completion leaves the proposed induced
53-vertex witness triangle-free with no increased independence number.
The cut bound remains valid for the parent after completion.

## Exact exhaustion to six cases

A circulant is specified by distances 1,…,floor(n/2); the last has
a single orientation if antipodal, every other distance has two.
Translation puts a triangle at vertices 0,i,j. Each such triangle gives
a forbidden singleton, pair or triple of its distinct distances. The
main enumerator constructs this forbidden-family table explicitly, then
enumerates all allowed masks by adding increasingly indexed bits,
dropping future bits that would create a listed pair or triple. Parents
are tested only when every added bit would violate a constraint.
It uses the exact cut and independence tests above. Multiplication by
each unit modulo n maps distances through absolute least residues
and preserves admissibility, so only the numerically smallest mask
in that orbit needs to be retained.

A separate enumerator uses a full adjacency row and cyclic rotations;
a direct rotated-row intersection detects a triangle at zero, without
any forbidden-family table. It independently enumerates masks up to the
cut degree cap and checks maximality by testing every possible added
distance directly. Its independence routine uses binary include/exclude
recursion, not the main list scan. The two searches agree: no survivor
for 53–62 and six unit representatives (36 masks before quotient) for 63.

## Spectral certificate

This step holds more generally for any finite abelian translation group A.
Write n=|A|. If its Cayley graph has a putative deletion set D of size r
and a parent independent k-set W, then y(a)=|D∩(W+a)|≥k−s for every a
whenever the induced target has independence at most s. Let
L=rk−n(k−s), the total nonnegative excess. For any nontrivial character χ,
using unnormalized Fourier coefficients and the triangle inequality,
|D̂(χ) Ŵ(χ)|≤L. Indeed the product is the modulus of the coefficient of
y, which equals the coefficient of y−(k−s), and those terms are
nonnegative and sum to L. If several witness sets of size k are supplied,
choose the strongest separately for each character:
  |D̂(χ)|² ≤ L² / max_W |Ŵ(χ)|².
When each denominator is positive, summing gives a necessary condition
via exact Parseval, because the nontrivial Fourier energy of D is nr−r².
The bound uses only translations, not independence among Fourier modes.

For the six representatives n=63, r=10, s=11, k=13 and L=4. For each
representative, three literal independent 13-sets cover the 62 modes:
for every mode at least one has squared Fourier modulus >2. Thus
530 = 63·10−10² ≤ 62·4²/2 = 496, impossible.

The rational checker certifies all 18 sets directly, then certifies
the squared moduli via sum_{x,y∈W} cos(2πχ(x−y)/63). It brackets π
rationally using Machin's formula π=16 arctan(1/5)−4 arctan(1/239)
and 32 alternating terms per arctangent. It restricts each cosine's
argument by symmetry to [0,π], evaluates its 14-term alternating
Taylor lower sum at the rational midpoint, and subtracts the
π approximation error using |cos'|≤1. All inequalities use exact
fractions. The decimal displays are nonessential diagnostic margins.
No conjecture was resolved and this is not Lean-formalized.

## Replay

Run `sha256sum -c SOURCE.sha256 && sh replay.sh`. Requires
C++20 and Python 3 standard library only. There are no external
files or downloaded executables.
