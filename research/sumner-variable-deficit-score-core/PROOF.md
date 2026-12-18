# High-indegree cores with inward forests: a variable-deficit embedding theorem

**Sink-child theorem.** Let T be an oriented tree of order n with a hub p
having d≥1 incoming leaves and r≥1 outgoing children q_1,...,q_r. These
are all its incident edges. Each q_i is a sink in T: all its other incident
edges point into q_i, with no restrictions deeper in those branches.
Write A_i for the total order of the components at q_i after removing
its core neighbors p,q_1,...,q_r, and A=∑A_i. Thus n=1+d+r+A.
Let u_i≥A_i be a sufficient rootless neighbor-pool capacity for those
components and δ_i=u_i−A_i. If t=|{i:A_i>0}| is positive, assume

    d ≥ floor((r+t)/2) + max_{A_i>0} δ_i.

If t=0 there is no further inequality. Then T embeds in every tournament
on 2n−3 vertices. A child q_i need not be a leaf for embedding, but a
leaf q_i is required to apply this result to a leaf-parent family with
an opposite-directed attaching leaf. In this formulation t≤r−1 whenever
such an outward leaf exists.

A neighbor pool for an inward forest means a set of host neighbors all
pointing into the already placed root, where its signed rooted branches
are to be embedded disjointly. A sufficient cap u_i is obtained by
giving each branch of order b a rootless seat guarantee U_b, sorting
nonincreasing Δ=U_b−b, and taking the maximum of P+Δ over the cumulative
branch mass P through each job. All selected vertices point to the
root of the forest, so the actual image of each branch's attachment
vertex can be any of its vertices given by the rootless embedding.
Use u_i=0 for an empty forest. Classic bounds include U_1=1, exact U_2=2,
and [Dross–Havet](https://arxiv.org/abs/1812.05167)
U_b=ceil((42b−47)/16) at b≥2; a better independently applicable
seat guarantee can be substituted. In particular
U_b−b=ceil((26b−47)/16)≤floor(13b/8).
Since each P≤A_i, δ_i≤max Δ. Consequently for k=n−d,

    k ≤ floor((8n+13)/21)

is a sufficient size-only condition in this structural class, even
with unbounded branch sizes and arbitrary signs deeper inside. Indeed
r+b≤k−1 for each branch order b, and r+(13/8)b≤13(k−1)/8. This bound is
not asserted necessary, and the sharper t-sensitive and order-sensitive
conditions can accept substantially more cases.

## Score count and attachment proof

A tournament on m vertices has at most 2τ−1 vertices of indegree
below any positive integer τ: if h>0 are below, each has outdegree
at least m−τ, but the sum of their outdegrees is at most
h(m−h)+h(h−1)/2. If there are none the same bound is automatic.
For m=2n−3 and τ=d+A=n−1−r≥1 there are therefore at least 2r
vertices of indegree at least τ. Among them find an r-outstar with
center p' and any r of its successors S, since a tournament of order
at least 2r has maximum outdegree at least r.

List the r internal indegrees in T[S] as s_1≤...≤s_r. The last
r−j+1 vertices have average indegree in S at most
(j−1)+(r−j)/2, by counting edges from the first j−1 vertices and
within the suffix. Hence s_j≤floor((r+j−2)/2). Assign the t active
forest roots to the t lowest-indegree vertices of S; inactive roots
have no jobs. At an active q_i the number c_i of already occupied
core predecessors is its internal indegree in S plus one, accounting
for the known p'→q_i arc. In particular c_i≤floor((r+t)/2).

Embed the inward forests one after another. Before the i-th, if the
previous forests used mass B, then q_i still has at least τ−c_i−B
available compatible neighbors. Write R_i=A−B−A_i for the mass of
forests still after i. The exact sufficient inequality for this
global sequence is

    d ≥ c_i + δ_i − R_i.

The theorem's hypothesis implies all these inequalities in any
order of the active forests, by dropping the nonnegative R_i.
For a fixed forest-to-core assignment, the best such schedule
sorts nonincreasing c_i+δ_i. In an adjacent inversion, swapping
cannot increase either of the two prefix requirements: each is
bounded by the old later prefix's mass plus its larger offset.
One may also optimize over assignments of the active forests to
successors; the displayed uniform t-bound does not need that search.
The root p' sees all its selected core children as successors,
so they consume no predecessor seats at p'. The forests consume at
most A predecessor seats at p', leaving at least d for its leaves.
This proves the theorem and explains exactly where the known core
arcs save seats. For t=0 simply finish the mixed star.

The host bound cannot be decreased uniformly over this class:
take d=n−2, r=1, A=0. The tournament on 2n−4 formed by a regular
(2n−5)-vertex tournament plus one global sink avoids this mixed
star. Each nonsink has indegree n−3, while the sink has no outneighbor.
Allowing r=0 would admit a pure inward star, which a regular
(2n−3)-vertex tournament avoids. A lower bound on d is not otherwise
claimed necessary. Already the n=5 tree with d=1, r=2 and one
active single-leaf forest is accepted by floor((r+t)/2)=1 but not
by the unrefined r=2 condition.

## General core transfer

Let C be an oriented tree core containing p, of order h, with
r≥1 successors of p *inside C*. Suppose every tournament of order
2r contains C. Add d≥1 incoming leaves at p and arbitrary inward
forests at the other core vertices, yielding n=h+d+A. The same proof
places C into the high-indegree set for threshold τ=n−1−r. At most
h−1−r selected core vertices are predecessors of p, so after the
other forests at least d predecessor seats remain. At a core vertex i
other than p, if c_i counts its core predecessors then the exact
sufficient sequence inequality is

    d ≥ c_i + δ_i − (h−1−r) − R_i.

Taking c_i≤h−1 gives d≥r+max δ_i as a simple uniform test. If
additional successor arcs at i in C are known, they are not
predecessor losses: use c_i≤h−1−d_C^+(i). The optimal order again
sorts c_i+δ_i descending for a fixed image and assignment. Nothing
here requires the core to occupy a consecutive median block.

The same proofs allow the d incoming singleton attachments at p
to be replaced by a forest of mass d with an independently
established neighbor-pool capacity *exactly* d. In that variant
d is mass, not original incoming degree. To identify a particular
n−k leaf-parent class, use the actual number of p's incoming arcs
and require an outgoing leaf separately.

## A linearly expanding positive core

There are non-star cores satisfying the 2r premise. In any tournament
on 2r vertices take a vertex p of maximum outdegree D=r+a, where
0≤a≤r−1. Let B=N^+(p) (size D), X=N^−(p) (size x=r−1−a).
Counting the outdegrees of X, their arcs to p and their internal arcs
gives at least x(x+1)/2 arcs B→X. Within B, let s_v be each vertex's
outdegree there. The total shortage ∑(a−s_v)_+ is at most a(a+1)/2:
if there are l vertices with s_v<a, they have total internal
outdegree at least binom(l,2), and l a−binom(l,2)≤a(a+1)/2.
It follows that the average over q∈B of

    |N^+(q)∩X| + min(a,|N^+(q)∩B|)

is at least

    a+[x(x+1)−a(a+1)]/(2D) = [2a²+r(r−1)]/[2(r+a)].

For an integer number t no greater than the ceiling of this bound,
some q has t available outneighbors, using at most a from B.
After allocating those t as additional children of q, there
remain enough vertices of B to select the other r−1 original
successors of p. Thus the core consisting of an r-outstar whose
one child has t additional outward leaves is 2r-unavoidable for

    t ≤ λ_r = min_{a=0,...,r−1} ceil([2a²+r(r−1)]/[2(r+a)]).

For all r≥1, λ_r≥floor(4r/9). Indeed the unsimplified numerator
of the difference from 4r/9−1/2 is
2(a−2r/9)²+r²/81+a≥0, and ceil(y−1/2)≥floor(y).
In particular λ_r≥1 at r≥2 (for r=2 compute λ_2=1;
for r≥3 the linear bound suffices). This expands an entire family
with positive children below an outstar child, rather than requiring
them all to be sinks. Any of the new core vertices may then carry
inward forests by the core transfer. This is a sufficient core
condition, not a claim of the exact value for these cores or an
optimal universal theorem.

## Primary comparison and exact controls

[Reid–Wormald's Embedding oriented n-trees in tournaments](https://research.monash.edu/en/publications/embedding-oriented-n-trees-in-tournaments/)
and [Havet–Thomassé](https://doi.org/10.1002/1097-0118%28200012%2935%3A4%3C244%3A%3AAID-JGT2%3E3.0.CO%3B2-H)
address near-regular hosts, particular caterpillars and median-order
arborescence methods. This packet has a specific high-score core
hypothesis instead: accepted trees can have arbitrarily many
internal levels or a non-caterpillar branching core, and the host
order is 2n−3. These older results cover many overlapping examples.
[Kühn–Mycroft–Osthus, Theorem 1.1 and Lemmas 2.5–2.6](https://arxiv.org/abs/1010.4430)
prove Sumner's bound 2n−2 for sufficiently large n and include
related near-outstar and extending-a-core methods; the stated
explicit 2n−3 guarantee is a different restricted finite statement.
[Benford–Montgomery, Trees with many leaves in tournaments](https://arxiv.org/abs/2207.06384)
give asymptotic bounds depending on leaves and maximum degree; some
overlapping regimes may be covered by those bounds. The [Mat
inward-decorated spine preprint](https://doi.org/10.5281/zenodo.24674626)
has a directed spine and different conditions and host bounds. No
claim of literature priority, the general conjecture, or full Lean
formalization is made.

The C++ controls independently generate all small rooted targets in
the sharpened sink-child range by Prüfer codes and signed rooted
isomorphism, checking every labelled tournament for n=3,4,5.
They select a high-score core, verify its indegree and prefix
bounds, then independently backtrack over all admissible injections
extending that fixed core, rather than assuming that another working
core exists. Separate tests exhaust every tournament on 2,4,6
vertices for the positive fan core, compare its constructive
embedding to an independent unrestricted search, and replay 3,600
seeded larger fan embeddings. The explicit obstructing tournaments
and the integral λ_r inequality are checked separately. The proof
above is analytic; no conclusion depends on this finite census.

## Optional application to the audited stable deficit-17 profiles

The same analytic rule subsumes a large disjoint portion of the previously
hard e=0 profile set. At the stable base n=33 take d=16. With all outgoing
children of p sinks, use the star core. If exactly one outgoing child
has positive children, they are all sinks in the retained positive
profile, and their count fits λ_r, instead use the fan core. In
both cases the remaining component mass A is at most 16−r (minus
the extra fan vertices), so the independently verified small-order
capacity 2b−2 for 2≤b≤15 gives d≥r+max_i δ_i. The separate
`project17.py` optional check reads the exact GROUPS.ndjson from
the independent host63 evidence archive (SHA-256 of evidence archive
`b4bf6ee22b28856a6c3c6e857b94e60e9a64d07e7e8c786794d0f42db1b219fe`).
It counts 3,106,525 sink-child and 2,694,703 positive-fan words,
5,801,228 disjoint in total, from the 13,909,481 conservative
misses of the older directed-arm test. This is an alternate analytic
proof for already closed classes, not an additive increase in coverage
and not a dependency of the general theorem.
