# Thin selected multiplication, compressed sensing, and exact signed C4

This packet verifies the requested primary sources, identifies an
exact limitation of the natural separable sketch transplant, and
gives an exponent-preserving reduction from signed scalar counting
to exact unweighted scalar counting. No unrestricted improved
exponent or priority is asserted.

## What the primary results compute

[Alman–Vassilevska Williams, Theorem 25 and Corollary 26](https://arxiv.org/html/2610.06783v1)
already compute exact polynomial-range signed integer selected
entries, not just Boolean support. Corollary 26 permits outer
size N on both axes and inner D with N≥D^18. The stated cost
is O(N²/D^.063 + |W|D^.437), below N² when |W|≤N²/√D.
[Majdoddin, Theorem A](https://arxiv.org/html/2610.17420) extends
the admissible exponent of D relative to N to <.17227 (savings
can approach zero at the end). This is genuine exact selected
multiplication, but the sharp C4 rectangle is not thin that way.
In the rotated C4 contraction C=A S, A is high-by-low and S
low-by-high, with outer h=m^β, inner R=m^n, β≈.55981649 and
n≈.77990825. Even permuting a trilinear orientation makes its
smallest exponent exceed .71 times the largest. To use AV with
both full outer axes and slice its inner into D=m^d calls, d≤β/18,
one certifies at least n+2β−1.063β/18≈1.86648 in the aggregate
preprocessing expression, before query charges. This is a
comparison of the stated bound, not a lower bound on its
preprocessing for those inputs.

[Output-Sparse Matrix Multiplication Using Compressed Sensing,
Theorems 1, 2, 13, and 14](https://drops.dagstuhl.de/storage/00lipics/lipics-vol392-approx-random2026/html/LIPIcs.APPROX-RANDOM.2026.40/LIPIcs.APPROX-RANDOM.2026.40.html)
uses actual nnz(AB), not the known wanted mask. In Theorem 14,
columns recovered from Hc are only certified when the full column
has at most t entries; counting sparse masked positions does not
bound its unwanted tail. [Graia](https://arxiv.org/abs/2608.18496)
improves deterministic exponents with sketches on two axes, still
for actual output. A stronger known-mask OSMM promise is therefore
not available. Boolean structural recovery does not automatically
remove arithmetic cancellation: it can identify which masked
products could be nonzero, not their signed values. Conversely,
exact unweighted witness counts are sufficient, as below.

## A projected product can require full dimension even for one scalar

Use the previous random four-factor instance at degree scales. There
are h first-high U and h second-high V vertices, and R=hB low X
and Y vertices; h=Θ(B^(2/a−2)), a=(7−√19)/6. Each X row draws
B iid uniform U neighbors and B iid uniform Y neighbors independently.
Bernoulli probabilities for Y×V and U×V are respectively B/h and
B²/h; dedup precludes repeated graph edges. Write A=U×X, L=X×Y,
D=Y×V and M=U×V for the weighted first, low, last, and high factors.
The rotated mixed scalar is ⟨M,C⟩ where C=A L D. All supergraph
supports are fixed before weighted evaluation; weights zero may
occur on structural edges. We work over a field F_p of polynomially
large characteristic p (or over rational numbers with arbitrary
weights, for the algebraic claim). All finite-field weight values
can be represented by O(log m)-bit signed integers.

With high probability the following three matching conditions
hold simultaneously:

* For each v∈V the set X_v of X rows that reach v through L,D
  has size Θ(B³). For fixed v this follows by conditioning on
  its Θ(B²) Y neighbors and then using independent draws per X row.
  U has a matching into X_v along A. For a fixed subset I⊆U of
  size r, its touched X_v count is binomial with mean
  Θ(B³ min(1,rB/h)), since A is independent of L,D. For
  r≤h/B this is Ω(rB⁴/h)≫r log m; for r≥h/B it is Ω(B³)≫h.
  Chernoff plus a union bound over I and v proves Hall.
* For each u∈U its A-neighbor X rows number Θ(B²). Their Y
  neighbors drawn by L have a union Y_u of size Θ(B³), since
  Θ(B³) iid draws into hB slots have sparse occupancy and
  fail a small constant fraction bound with exponentially
  small probability. Then V has a matching into Y_u along D:
  for fixed I⊆V of size r, independently over y∈Y_u, the
  probability to hit I is Θ(min(1,rB/h)), so the same
  Hall union bound applies. Conditioning on Y_u does not
  alter D.
* M's structural graph has a perfect matching. For each subset
  of size r≤h/2 on either side, absence of r distinct neighbors
  means there exists a forbidden opposite set of size h−r+1,
  probability ≤(1−B²/h)^(r(h−r+1)). Summing over both
  choices of sets and over r gives o(1) since B²≫log h.
  Any Hall failure of size r>h/2 creates a failure of size
  h−r+1 on the opposite side; at odd h the same argument
  may use ceil(h/2) throughout.

Fix a topology for which all matchings exist. Fix generic first
weights A so A[:,X_v] has rank h for every v, generic last
weights D so D[Y_u,:] has rank h for every u, and generic high
weights M so rank M=h. A chosen matching of each condition
gives a nonzero determinant polynomial: its monomial is distinct
from every other permutation's monomial. The product of the
determinants for each separate matrix is also nonzero, of degree
at most h² (use independent variable per edge); hence weights
avoiding its zeros exist over F_p for p>h²+1, and may be required
nonzero by sampling from F_p\{0}. The rank proof uses existence,
not randomized decoding of the requested scalar.

One-sided case: Keep that A and M fixed. Let P be any common
left projection chosen from their weights and every factor's
topology, but not the weak weights L,D. Suppose a decoder can
recover ⟨M,C⟩ from P C and any fixed side information. For each
v, restrict D to its v column (unit available edges, zero
elsewhere). By setting one weak L edge per reachable X row, all
entries L D[:,v] on X_v can be varied independently. Thus
the attainable C values include every w e_v^T with w∈F_p^h,
and D is fixed within that experiment. For any w∈ker P
compare this C to zero. Both observations P C are identical,
so exact correctness forces M[:,v]^T w=0. As v varies,
ker P is annihilated by every column of full-rank M. Hence
rank P=h. Nonlinear or global decoding cannot help; the
conclusion also holds if the decoder additionally sees D
as fixed side information in each experiment.

Two-sided case: Let P,Q be common left and right projections,
chosen using M and all topology but neither A nor D nor L
weights. Suppose the decoder sees only P C Q (and fixed
optional A,D side information in each comparison, not L).
The one-column experiments again force rank P=h; otherwise
P annihilates a nonzero attainable column perturbation.
For the right rank, keep D fixed at its generic matching
weights. For each u, set A zero except row u, where all
available coefficients are one. For each y∈Y_u select one
witness x; varying the corresponding L edge spans arbitrary
coordinates on Y_u, independently for those y. Thus C can
be every e_u w^T with w∈F_p^h. Comparing w^T Q=0 to the zero
matrix forces every row of M to annihilate the left kernel
of Q, and rank Q=h. The two experiments are allowed to use
different weight assignments; projections must be the same.
The statement does not exclude projections using all actual
input weights, projections trained separately per target
column, nonseparable sketch measurements, indicator-based
branching, or access to unsketched weak L. In particular the
one linear measurement ⟨M,C⟩ is trivially sufficient, but
is not produced by these factor-preserving sketches more cheaply.

## Positive equivalence: signed scalar from exact indicator counts

Let G be any loop-free simple undirected graph with signed
O(log m)-bit integer weights and weighted symmetric adjacency
W. Make four vertex copies with edges between consecutive
layers modulo four, placing each original endpoint order in
each layer relation. A simple cycle using all four relation
colors traverses exactly one vertex of each layer, uniquely
in the order 0,1,2,3 starting at layer 0, and each ordered
closed original 4-walk gives precisely such a cycle in the lift
(even when original opposite vertices are equal). Thus this
weighted colored count is trace(W⁴).

Expand each relation independently into signed binary weight
digits. For each tuple of four bit positions and signs, restrict
that relation to edges whose chosen bit is 1 with that sign.
The resulting scalar term is an unweighted four-color count.
Get that count from 16 ordinary unweighted simple-C4 calls by
inclusion–exclusion on omitted layer relations: one ordinary
cycle survives iff it uses all four relations. There are O(log⁴ m)
calls times constant sign/color factors, each using O(m) edges.
Doubled counting of orientations does not occur in the layered
step because the direction from layer 0 toward layer 1 fixes it.
The opposite-equality terms in trace(W⁴) are analytically

    2 Σ_v (Σ_u W[v,u]²)² − Σ_{u,v} W[u,v]⁴,

by inclusion–exclusion on the events x0=x2 and x1=x3.
Subtract them and divide by 8, the number of ordered cyclic
traversals per original simple cycle. All extra arithmetic
fits O(log m)-bit words up to a fixed constant factor and adds
at most m polylog(m). Thus for scalar exact counting in the
specified word model, positive/negative weights do not change
the best asymptotic exponent compared with exact unweighted C4.
Earlier simple-vs-multigraph bit-lift techniques are documented
in [Dudek, §2.2](https://bip.uni.wroc.pl/download/attachment/48023/rozprawa-doktorska-bartlomiej-dudek-z-kodami.pdf);
this explicit variant does not claim priority.

What cannot substitute for an indicator **count** is merely
a Boolean existential answer per output, with a bounded
number of subsets of witness labels. In the black-box rule
query(Q)=1 iff a hidden witness set intersects Q, to recover
its exact size, even adaptive zero-error testing must query
each singleton on the full witness set: for any unqueried
singleton {i}, removing i leaves every observed answer
unchanged. This does not limit algorithms that can use raw
input geometry or correlations across many masks.

All results leave the unstructured exact masked contraction
open. No change to the unrestricted C4 exponent is claimed.
