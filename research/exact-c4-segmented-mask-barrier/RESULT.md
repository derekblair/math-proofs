# Limits of shared row hash buckets and full unmasked bucket products

An exact structural certificate, relevant to the lazy joint
intersection question. It rules out two specific shared segmentation
strategies, not all masked algorithms or signed scalar arithmetic.
No unconditional algorithmic improvement is claimed.

## Model and scale

Write a=(7−sqrt(19))/6, β=1−a, n=1−a/2. Use the four-relation
random layered witness of the overlap-replication proof: high sides
U,V have size h=Θ(B^(2/a−2)), low sides X,Y have N=hB.
Each x draws B independent uniform U neighbors, and independently
B uniform Y neighbors, deduplicating both. Edges Y×V are independently
Bernoulli(B/h); high U×V relation E is independently Bernoulli(B²/h).
Call its adjacency matrix H. Write A for U×X left incidence and S for
X×V weak two-hop counts (unit original weights for the support-control).
The mixed scalar, for arbitrary original edge weights and with
weighted products defining A,S,H, is ⟨A S,H⟩. It suffices to give a
unit-weight witness for the worst-case cost of the proposed templates.
Total edge scale is m=Θ(hB²); exponents of h,B,N are β,a/2,n.
Each A column has Θ(B) U neighbors; each S row has Θ(B²) V marks
and each S column has Θ(B³) rows, all simultaneously with high
probability by elementary Chernoff bounds. Dedup loses only a constant
factor uniformly and only lowers upper bounds computed via IID draws.

## Jointly occupied buckets cannot be materialized lazily

Let k=ceil(h/B), rounded without consequence. With probability
1−o(1), **every** subset R⊆X of size k (or any size between k and
2k) has Ω(h) U parents in A and Ω(h) V marks in S.
For A, kB=Θ(h) IID draws into U: expected distinct count is Ω(h),
and chance of fewer than a sufficiently small constant fraction is
at most exp(−Ω(h)) by a union bound on all candidate occupied sets.
The same argument for X→Y with hB target slots and Θ(h) draws
gives Ω(h) distinct Y centers, with even stronger tail.
Condition on the latter neighbors for a fixed R. Each high V
column fails to have any mark with probability at most
(1−B/h)^(Ω(h))=exp(−Ω(B)), independently across V. A positive
fraction of missed columns therefore has probability exp(−Ω(hB)).
Union over all subsets R, whose log number is O((h/B)log m)=o(h),
proves the simultaneous guarantee. By monotonicity every R≥k
also has both occupied sides of size Ω(h).

Independently the high relation E has Ω(hB²) edges between
every Ω(h)-sized U and V subsets. For a fixed pair of such sets,
the mean is Ω(hB²) and failure exp(−Ω(hB²)); total number of
set pairs is at most 2^(2h). Consequently *every* balanced
shared partition of X into cells of size between k and 2k has
Ω(B²) cells in which Ω(m) high edges simultaneously have both
separate sets occupied. This holds even for a permutation,
hash, or range split chosen after inspecting every support.
Thus a prefix or sorted-range method that explicitly visits
every jointly occupied (edge,cell) state at this scale must
do Ω(mB²)=m^(1+a+o(1)) work. The result prices records, not
the number of valid row identities in those cells, and does
not assume such state materialization is necessary in general.

In contrast, the number of supported masked triples (u,x,v),
with (u,v)∈E and both factors A[u,x],S[x,v] structurally
present, is O(B⁶ m^ε) w.h.p. for every fixed ε>0. Indeed after
conditioning on all non-high factors every x provides O(B³)
unmasked possible triples; high-edge thinning by B²/h gives
expectation O(B⁶), and Markov yields the stated bound. Summing
over disjoint cells, at most this many states can really have
a matching row identity. The gap between the jointly occupied
state exponent 1+a and masked witness exponent 3a is 1−2a>0.
A method that skips empty states using shared exact algebra or a
genuinely batched data structure is explicitly outside the bound.

## Uniform unmasked support for arbitrary low-row subsets

On the same witness, the actual unit-weight unmasked product
restricted to R⊆X has

    |supp(A[:,R] S[R,:])| = Θ(min(h², |R| B³))

simultaneously for every R. The upper bound is immediate from
h² positions and O(B³) pairs per row. For the lower bound:

1. For every two distinct X rows x,x', their X→Y neighborhood
   overlap is O(log m) w.h.p. Conditional on one row, the other
   makes B IID draws with hit probability ≤B/N (mean ≤B/h<1).
   A binomial exponential tail and union over N² pairs applies.
   Given the two neighborhoods, a V column is marked by both
   either by a common center, or by two distinct centers.
   Its probability is O(B log m/h + B⁴/h²)=O(B⁴/h²) since
   h=o(B³/log m). Distinct column events are independent given
   the neighborhoods, so uniformly across all row pairs
   |supp(S[x,:])∩supp(S[x',:])|=O(B⁴/h); the binomial mean
   upper bound B⁴/h is polynomially larger than log m.
2. Uniformly for every R⊆X, I⊆U, the number of A edges between
   these sets is O(|R| B|I|/h+(|R|+|I|)log m). Before dedup it
   is binomial with mean |R| B|I|/h, and the exponential moment
   at log 2 gives a simultaneous discrepancy bound by a union
   over sizes and subsets. Fix a nonempty R, r=|R|. Remove all
   U columns with more than K(rB/h+log m) neighbors into R,
   with a sufficiently large constant K. For the removed set I,
   write e=e(R,I). The uniform bound is
   e≤C|I|(rB/h+log m)+C r log m≤(C/K)e+C r log m.
   Thus only O(r log m)=o(rB) A edges disappear, leaving
   Θ(rB) A edges and max restricted U degree O(rB/h+log m).
3. Each retained A edge contributes Θ(B²) (u,x,v) paths, so
   total T=Θ(rB³). For product multiplicities t_{u,v},
   ∑ binom(t_{u,v},2) equals the sum over row pairs of their
   retained A-overlap times weak-mark overlap. By step 1 this
   is O((B⁴/h)·∑_u binom(d_R(u),2))
     = O((B⁴/h)·rB(rB/h+log m)).
   Therefore ∑ t_{u,v}² ≤ O(rB³(1+rB³/h²)), because
   (B²/h)log m=o(1).
   Cauchy–Schwarz gives at least Ω((rB³)²/∑t²)
   =Ω(min(h²,rB³)) distinct positions even after deletion.
   Positive unit weights ensure these positions are truly
   nonzero, not just symbolic support or potential witnesses.

Hence any shared segmentation into buckets of size at most
r0=h²/B³ that materializes the full unmasked products pays
Ω(NB³)=m^(1+a+o(1)) just in output, regardless of its sparse
product backend, even without writing the true masked result.
Nonuniform sizes are allowed. For large buckets r≥r0,
ordinary dense arithmetic is conventionally charged by the
current all-field bound W(β,log_m r,β) since both projections
have Θ(h) active vertices. 1-Lipschitz continuity in the
third axis (direct from the explicit curve) and
W(n,β,β)=1+a ensure cost at least r·m^(1+a−n+o(1))
as a *certified charge*. This remains true in any mix of
small full sparse products and large ordinary dense calls.
It is not a lower bound on large rectangular arithmetic.

The standard equal-input-sparsity FSMM plug-in is not a better
large-bucket certification even though full output might be
cheaper to write. For a particular large bucket r=m^k the
larger input NNZ exponent is u=k+a; the output exponent is
2β. In the usual nonvacuous fixed-point scheme
W(s−u,2u−s,u+2β−s)=s, the sum of the latter two arguments
gives s≥u+2β/3. Including all N/r buckets of that scale
charges ≥n+a+2β/3=5/3−a/6>1+a. Per row this inequality is the
same, so allowing varying large sizes does not lower the sum
of these certified charges. This uses the usual symmetric
max-of-inputs bound, not a limitation of asymmetric sparse
product algorithms or a new lower bound for FSMM.

## Model boundary and sources

[Amanov–van den Berg–Zuiddam, Cor. 4.17](https://arxiv.org/html/2610.30054v1)
gives the explicit ordinary rectangular curve. The FSMM fixed point
is from [Abboud–Bringmann–Fischer–Künnemann](https://arxiv.org/pdf/2309.06317)
and has the deterministic arbitrary-ring counterpart
[Graia, Theorem 1.1](https://arxiv.org/abs/2608.18496); their promises
concern actual output, not the HH-filtered output. Generic online
set-intersection structures [Goldstein et al. ICALP 2020](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2020.74)
and the word-parallel trie work [CPM 2023](https://drops.dagstuhl.de/storage/00lipics/lipics-vol259-cpm2023/LIPIcs.CPM.2023.1/LIPIcs.CPM.2023.1.pdf)
do not give here a masked product on disconnected, overlapped
query supports that avoids both pairwise state materialization
and full unmasked product output. The known
[AKLS uncolored lister](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2023.25)
cannot be used as a rainbow lister with the same t guarantee.
The proven statements leave exactly the jointly mask-aware
or shared algebraic rejection route open. No priority assertion.
