# The remaining 1/48 gap in sparse exact minimum-witness product

The problem is to report the first witness for **all** entries of a Boolean
n×n product when the inputs together have O(n^{5/3}) ones. The published
working draft [#252](https://github.com/derekblair/math-proofs/pull/252)
gives O(n^{113/48+ε}) by middle pruning plus two-sided block refinement.
[Fischer §6.6, Lemma 6.13](https://arxiv.org/pdf/2603.27736) gives the
inherited exponent 7/3 conditional lower bound under the APSP Hypothesis:
his instance has n^{1/3} original inner labels and n^{1/3} possible
values, and the constructed n labels (k,x,y) yield at most
n·n^{1/3}·n^{1/3}=n^{5/3} ones on either side. No lower bound or optimum
claim here is made for minimum witness beyond that published reduction.
No improvement of the 113/48 upper bound was obtained in this pass.

## Exact optimum of the current budget expression

Write d=n^θ for middle-degree enumeration, u=n^η for terminal sparse
scans, n^γ for first interval size, and T=n^{2+δ} for the target.
Keep only the unmodified #252 four worst-case accounting terms, not
actual-instance improvements, and use the explicitly proved rectangular
upper curve w(γ)=2 for γ≤1/2 and 1+γ+1/(4γ) otherwise:
[Amanov–van den Berg–Zuiddam, Corollary 4.17](https://arxiv.org/html/2610.30054v1).

The enumeration and scan terms force θ≤1/3+δ and η≤δ. The refinement
term is n^{w(γ)−1+5/3−η}, forcing w(γ)≤4/3+2δ, hence δ≥1/3. If
δ≤17/48, monotonicity of the upper curve forces γ≤2/3. The retained
middle envelope has exponent min(1,5/3−θ)≥4/3−δ (using δ≥1/3);
this exceeds γ in the whole region. The initialization term therefore
has exponent at least

    (4/3−δ) + w(γ)−γ ≥ (4/3−δ) + 11/8,

since w−γ is decreasing and takes 11/8 at γ=2/3. Requiring this to
be at most 2+δ gives δ≥17/48. Equality is attained at
(θ,η,γ)=(33/48,17/48,2/3). This proves only an optimum of these
worst-case *upper charges*, not an instance-level or algorithm lower
bound.

More generally, if one changes only the full ordinary rectangular
backend in that budget, δ=1/3 would require w(γ)=2 (from refinement)
and γ≥2/3 (from initialization). The original
[OpenAI November 24 preprint](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026)
claims exact square exponent 9/4 in formal arithmetic and gives only
1/2≤α≤2/3. The subsequent
[Vassilevska Williams rectangular preprint, Theorem 1 and Corollary 2](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf)
claims that the full same curve is exact over every field, hence α=1/2.
These are recent preprint claims, not independently proved in this
packet. If the rectangular lower bound holds, changing only the
generic dense arithmetic backend cannot close the gap in the same
worst-case accounting. That does not constrain alternate Boolean
algorithms or computations that use known input structural zeros.

## A sufficient masked primitive and a restriction on dense tiling

Target δ=1/3; set d=n^{2/3}, u=n^{1/3}, and first block length
n^{3/4}. The first ordinary products cost n^{1/4+25/12+o(1)}
=n^{7/3+o(1)} under the proved curve. Every later level has at most
n² requested cells in total; each cell currently belongs to a
single known-positive interval. At most one daughter query per cell
is needed: a negative in its left daughter certifies that a positive
parent has a witness in the right daughter. The sum of the retained
larger-outer dimensions r=max(R,C) across batches is O(m/u)
from the two-sided threshold. Thus an exact generic Boolean
wanted-entry algorithm on r×K by K×r, K≤n^{3/4}, with time

    O((nr+n^{1/3}|W|) n^ε)

would close the gap by summing over arbitrary wanted masks W at
each level. Input/output assembly is included; this is a sufficient
condition, not an asserted backend. More weakly an aggregate
version across disjoint middle intervals would suffice.

There is a limitation of a particular implementation: cover all
wanted entries with independently computed complete ordinary
rectangular subproducts using the original full inner dimension K
and, if desired, individually evaluated full-length dot products.
For r=n, K≈n^{3/4}, choose an n×n mask by including each entry
independently at probability n^{−1/2}. There exist masks with
|W|=Θ(n^{3/2}) and simultaneously for all nonempty rectangles X×Y,

    |W∩(X×Y)| ≤ C(n^{−1/2}|X||Y|+(|X|+|Y|)log n).

To see this, for fixed rectangle with mean μ and s=|X|+|Y|,
the exponential Markov bound E[e^Z]≤exp((e−1)μ) shows
P(Z≥4μ+4s log n)≤n^{−4s}; there are at most n^s rectangles
at fixed sizes. Union bound and concentration of |W| prove
existence. Thus the mask itself is known to the tiling algorithm.

Condition on the recent square lower bound ω_F=9/4 for formal
arithmetic (or simply assume this assertion as a hypothesis).
For any complete ordinary tile with positive outer dimensions
x=|X|, y=|Y| and middle K, cyclic tensor multiplication gives
its asymptotic rank at least (xyK)^{3/4}: its three rotations
tensor to the square tensor of dimension xyK, and rank is
submultiplicative. Flattenings supply in addition max(Kx,Ky);
bilinearization supplies the same formal arithmetic cost lower
within a constant factor. Since xy≤n² and K≈n^{3/4}, the first
bound is at least Ω(n^{1/16}xy), whereas the flattening
bound is at least Ω(n^{3/4}(x+y)). Hence the sum of the
per-tile costs, with each scalar formal dot viewed as a 1×1 tile,
is at least Ω(n^{9/16}/log n) times the number of marks covered
(counted with multiplicity). Any cover costs
Ω(n^{33/16}/log n), beyond the wanted target n^{2+ε} here.
The same argument gives a positive power gap for any square
exponent strictly greater than 24/11 by changing 3/4 to ω_F/3.

This is a restricted *design* barrier. The independent calls
pay their complete arithmetic costs; they may not use a common
preprocessor across overlapping tiles, split the middle and share
encodings, or directly compute requested entries without materializing
unrequested ones. The arithmetic tile can have completely arbitrary
dense symbolic inputs; this does not lower-bound Boolean detection,
binary sparse factors, or the sparse minimum-witness problem. Indeed
answering only the requested entries, using either sparsity in the
factors or other symbolic Boolean properties, is the likely route.

## Modular implementation audit of the existing bound

Each padded shape required by #252 lies in a finite rational grid
for fixed ε>0. Over Q, choose a fixed base block size and exact
bilinear rank factorization for each shape with exponent within ε
of the stated upper curve. Tensor powering uses L=O(log n) levels.
If its rank is R, each fixed encode/decode map has fixed dimensions
and can be applied along one factor of the tensor array at a time;
since R dominates all flattening dimensions, the total work is
O(R^L L), including the transforms. This avoids charging an
explicit dense growing transform. Finite many fixed rational maps
introduce finite many bad denominator primes. A deterministic sieve
produces p∈(n,2n) outside that set for sufficiently large n, and
reducing the fixed bilinear identities gives valid algorithms over
F_p through all tensor powers. The arithmetic and address data are
O(log n) bits, with constant many words if a product is double width.
Every Boolean dot is an integer in [0,n], hence positive iff its
residue is nonzero. There is no random cancellation, hidden
n-dependent rank-scheme coefficient size, or reliance on converting
a general formal arithmetic program with input-dependent divisions.
The existence version uses fixed hardcoded base schemes; it neither
implements nor times the fastest theoretical matrix backend.

Replay `python3 verify.py` checks the exponent witnesses, budget
tradeoffs and the modular tensor-power principle on independent exact
integer controls. It does not prove the external matrix lower bounds,
time an asymptotic backend, or formalize either throughput claim in Lean.
