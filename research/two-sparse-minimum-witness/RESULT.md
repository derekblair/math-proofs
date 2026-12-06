# Sparse exact minimum-witness product via middle pruning and two-sided refinement

For Boolean A,B of order n, let m denote the total number of nonzeros
in both matrices. Output, for **every** i,j, the smallest middle index k
with A[i,k]=B[k,j]=1, or a sentinel. There is no promise about the product's
actual support, rank, or ordering of input degrees. For any fixed
x∈[1,3/2] and m=O(n^x), the algorithm below takes
O(n^{(3+x)/2+ε}) deterministic word-RAM time for every ε>0. In particular
the bound is O(n^{9/4+ε}) at total sparsity O(n^{3/2}). For slightly
denser m the same method has another explicit branch below. The dense
unrestricted exponent is not improved.

## Split and serialize the first positive block

Let d,u be integer thresholds and b a power-of-two block size up to n.
For middle index k define its two degrees l_k=|{i:A[i,k]=1}| and
r_k=|{j:B[k,j]=1}|. If either degree is at most d, enumerate its full
Cartesian witness rectangle and record k by minimum update to an initially
sentinel n×n answer array. The sum of rectangle sizes is ≤
d Σ_k(l_k+r_k)=dm. Discard those labels.

For every remaining label both degrees exceed d; at most
h≤m/d labels remain. Keep their original order and partition into
b-sized consecutive blocks (the last may be shorter). For each block,
form its restricted n×blocksize and blocksize×n matrices, compute
an exact Boolean product, and assign each as-yet-unassigned positive
cell to this earliest positive block. Stop immediately if h=0.
This initial pass costs O(n^{w(γ)+ε}(1+h/b)) when b≈n^γ and
w(γ) bounds the exponent of n×n^γ by n^γ×n multiplication.
The loop can stream blocks. Assignments are for the surviving labels
only, regardless of what the discarded-label pass found.

## Sparse inspections and ragged daughter products

Each active cell is at a known positive interval and needs its minimum
from inside that interval. Compute the interval-local row and column
counts from original sparse lists. If either side has at most u
nonzeros there, scan only the sparse side, checking opposite membership,
and get the exact minimum from this interval. A cell only pays this
terminal inspection once. An interval of length one is also terminal.
Take the minimum with the previously stored discarded-label answer.

Otherwise its row and column must both have >u nonzeros there. Retain
only such rows and columns. Multiply the associated exact Boolean
submatrices on each daughter interval, keeping the same outer vertex
sets. This tests all potentially continuing cells, regardless of how
irregular their unresolved mask is. Send each to its left daughter when
that contains a witness, and to the right otherwise. The parent was
positive so the destination is positive. Induction shows the minimum
for surviving labels is not lost. Matrices formed for a daughter query
length K may contain artificial zero padding, never artificial witnesses.

At a single depth disjoint intervals partition the middle labels.
The sum of retained row counts over parents is ≤nnz(A)/u before
daughter replication; similarly the sum of retained column counts
is ≤nnz(B)/u. Charge factor two for the daughters. Sparse lists and
counts for all considered intervals can be recovered by splitting sorted
adjacency lists, or built for the entire level and filtered afterwards,
in O((m+n²) polylog n) per level. Per-cell routing needs O(1) work per
level. Every volume required for a product or for reading its output is
charged within the rectangular multiplication time. Sparse selection
does not assume any structural properties of the unassigned-cell mask.

To handle daughter outer dimensions R,C, pad both to r=max(R,C)
and let a=log_n r. The [all-field rectangular bound of
Amanov–van den Berg–Zuiddam, Corollary 4.17](https://arxiv.org/html/2610.30054v1)
and homogeneity give the following displayed upper bound on the
exponent for multiplying (r×n^γ) by (n^γ×r):

    W(a,γ) = 2a                              when γ≤a/2,
             a+γ+a²/(4γ)                     otherwise.

For γ=0 the first branch applies. Define w(γ)=W(1,γ).
For all a∈[0,1], W(a,γ)≤a+w(γ)−1. If γ≥1/2 this follows from
a²≤1. If γ≤1/2 the first branch is ≤a+1; in the second branch
a<2γ gives γ+a²/(4γ)≤2γ≤1. Thus a ragged daughter product costs
O(r n^{w(γ)−1+ε}), independently of full cell masks.
To apply fixed-exponent multiplication schemes uniformly, round a
and γ upward to a finite grid of step at most ε/constant and use the
resulting finite family of padded schemes. Since one can always bound
increasing any shape exponent by Δ via a partition increasing cost
at most n^Δ, rounding changes the total exponent by at most ε.
The case r=0 is skipped; ceilings contribute only constant factors.

Therefore the complete running time, up to polylogs and n^ε, is

    n² + dm + n²u + n^{w(γ)}(1 + h/b)
           + n^{w(γ)−1}m/u,         where h≤min(n,m/d).

This includes output/materialization and at most log n refinement
levels. Boolean detections need not be randomized: use exact ordinary
products over a prime field p>n, so that a nonzero witness count
does not vanish. More formally for each finitely many fixed padded
shapes and fixed exponent tolerance, take a finite rational bilinear
scheme and recursively tensor it to arbitrary sizes. Only a finite
set of denominator primes is used; for n large choose a prime
p∈(n,2n) larger than them all (deterministic sieve O(n polylog n))
and reduce each scheme modulo p. Its scalar arithmetic, table indices
and witness labels occupy O(log n) bits. The finite schemes exist
over the rationals by the field-general asymptotic-rank bound; this
is a theoretical asymptotic algorithm, not a practical backend.
For the finitely many small n using direct algorithms is harmless.

## Parameter choices and comparison

Set x=log_n m in the following fixed-exponent statements, treating
constant factors as ceilings. Let γ=x−1 and let

    δ = (x−1)/2                      for 1≤x≤3/2,
        x−3/2 + 1/(8(x−1))          for 3/2≤x≤1+(1+sqrt(3))/4.

Take d≈n^{2+δ−x}, u≈n^δ, b≈n^γ. Substituting w(γ) from the
rectangular bound gives (2δ=x−3+w(γ)). The enumeration and scan
each cost n^{2+δ}, and refinement has exponent
(w(γ)−1+x−δ=2+δ). The initial h/b term has exponent at most
(w(γ)+2x−2−δ−γ=2+δ); the one-block padding cost
(n^{w(γ)}) is also at most this throughout the stated range.
At x=3/2, d=n^{3/4}, u=n^{1/4}, and b≈n^{1/2}.
The right endpoint marks the crossing with the one-sided benchmark;
use the minimum with available other bounds rather than claiming
improvement at higher densities.

For comparison, the explicit exponent from the primary
[Cohen–Yuster Algorithmica method, equations (9), (10), (12)](https://math.haifa.ac.il/raphy/papers/min-witness.pdf)
with this **same** rectangular curve has three charged terms
(1−γ+w(γ),,x−1−δ+w(γ),,2+δ).
At x=3/2 this expression is optimized by
γ=(1+sqrt(5))/4 and δ=(sqrt(5)−1)/4; the exponent is 2.30901699…
rather than the new two-sided 2.25. More generally when the
old balance lies in γ∈[1/2,1] it has
γ=(2−x+sqrt((2−x)²+1))/2;
its bound exceeds the new two-sided branch for
(1.5≤x<1+(1+sqrt3)/4).
For other x one may compare directly to the named algorithm or
the simple n m reference. This is an improvement to the charged
bounds of this named older method under an established two-sparse-input
regime and a shared current proved rectangular curve, not a lower
bound on another algorithm or a priority assertion.
The two techniques were already used separately for sparse ordinary
multiplication (middle pruning) and for sparse minimum witness
(Cohen–Yuster refinement). The point here is the combination with
two-sided ragged charging. The explicit dense 2.5 benchmark appears
in [Uznański §7](https://arxiv.org/html/2610.10494); for the
modern dense conditional lower context see [Fischer,
Universe Reduction for APSP §6.6](https://arxiv.org/pdf/2603.27736).

Run python3 verify.py for independent small-instance literal
min-witness controls, including exhaustive rectangular Boolean inputs.
The replay uses literal Boolean products as a correctness oracle, not
as a timing measurement of the asymptotic backend. No Lean claim.

## Sparsity of the existing APSP-conditional reduction

The construction in [Fischer, Lemma 6.13, p. 51 of the PDF](https://arxiv.org/pdf/2603.27736#page=52) already maps its hard rectangular min-plus instance to two matrices with total O(n^{5/3}) nonzeros. Its middle labels are triples (k,x,y), where both the inner index range and the entry alphabet have size at most n^{1/3}. For each (i,k), only its actual A-entry x yields nonzeros, one for each y, so A' has at most n·n^{1/3}·n^{1/3} nonzeros. The same count holds for B' with y fixed. The reduction's ordered triples preserve the minimum witness as described in the source. Thus at that precise density the primary APSP hypothesis rules out every O(n^{7/3−ε}) algorithm, and our upper exponent is 113/48 + ε, with a gap of 1/48 at the exponent limit. This is a sparsity observation about the known reduction, not a new lower-bound reduction.

Independent cold verification: 5,396 exact literal correctness cases, 10,201 exact rational shape inequalities, and 69 parameter checks. `sha256sum -c SOURCE.sha256; python3 verify.py | cmp - VERIFY.log` replays the controls.
