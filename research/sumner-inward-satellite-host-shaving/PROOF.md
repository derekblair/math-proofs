# Shorter tournament hosts for a hub with inward satellites

This theorem is non-enumerative and permits arbitrary signed tails of
unbounded depth. It strengthens the previous 2n−3 score-core method by
saving s tournament vertices, where s itself can grow linearly in n.

## Statements and notation

Take a tree core on vertices p, q_1,...,q_r and x_1,...,x_s, with
edges p→q_i and x_j→q_{a(j)}. Here 1≤s≤r, and the function a assigning
satellites to q_i is arbitrary. Adjoin d incoming leaves at p and
arbitrary attached forests at the q_i and x_j, with every attachment
arc directed **into** its core vertex. There is no restriction on the
orientations inside these forests. A q_i can serve as an opposite leaf
at p when it has neither satellites nor a nonempty attached forest;
this extra condition is required to call it a leaf-parent example,
not to apply the embedding theorem itself.

Let w=r+s, A be the total mass of the attached forests, not including
the d p-leaves, and A_X the mass at satellite vertices. For each such
forest at core vertex v choose a guaranteed neighbor-pool size u_v
at least its mass A_v and let δ_v=u_v−A_v. Here a pool consists of
compatible predecessors of the core vertex, and contains disjoint
rootless embeddings of all branches of that forest. Every selected
vertex already points into the core vertex, so the specified attachment
root of a branch can occupy whichever vertex its rootless embedding uses.
Define Δ=max δ_v and Δ_X=max δ_{x_j}; empty forests have surplus zero.
Write τ=d+A and W=A_X+s−1+Δ_X. The tree order is n=1+w+d+A.

**Multiple-satellite theorem.** If d≥ceil(8w/3)+Δ then every tournament on
**2n−3−s** vertices contains the tree. The exact ratio criterion in
the proof gives additional parameter choices; another sufficient set is
d≥w+Δ, τ≥4w−4, and τ−W≥2s.

**One-satellite refinement.** For s=1, d≥r+1+Δ alone suffices on
**2n−4** vertices. It has no large-τ assumptions.

A forest cap is obtained by giving each branch of order b its known
rootless cap U_b, sorting the branches by nonincreasing U_b−b, and
taking the maximum of the running mass through a branch plus its
surplus. Earlier branches consume just their actual orders, so this
is a valid greedy pool bound. In particular δ_v≤max_b(U_b−b).
From [Dross–Havet](https://arxiv.org/abs/1812.05167), use U_1=1 and
U_b=ceil((42b−47)/16) for b≥2 (the exact cap at b=2 is two).
This gives δ_v≤floor(13b_max/8)≤13A_v/8. Consequently k=n−d
can grow linearly: k≤floor((3n+8)/11) implies d≥ceil(8(w+A)/3)
≥ceil(8w/3)+Δ, since Δ≤floor(13A/8)≤floor(8A/3).
No assumption about a new universal order-b bound enters the theorem.

## The score split

Let m=2n−3−s=2τ+2w−1−s. Partition the host into the vertices L
of indegree at least τ and the complementary set H. If h=|H| then,
when h is positive, their internal indegrees already total h(h−1)/2,
whereas their total indegrees are at most h(τ−1). Consequently
h≤2τ−1 and |L|≥2w−s. The same result is immediate for empty H
since τ≥1.

### Case 1: L has a vertex with at least w successors within L

Use that vertex for p and choose any w such successors. They must
contain disjoint in-stars for the active q_i with their satellites;
use each remaining vertex as an inactive q_i. To see the greedy
construction, if a is the total number of active q_i, then before
placing an in-star with s_i≥1 satellites the remaining number of
vertices is at least (r−a)+(s_i+1). As r≥s and all other a−1 active
groups have a satellite, r−a≥s−a≥s_i−1. Thus at least 2s_i vertices
remain and one has at least s_i predecessors by averaging.
The resulting core has a helpful extra host arc p→x_j for every
satellite, not an arc required by the target.

All q_i and x_j belong to L. When placing the forest at v after
previous forests of total mass B, at most w other core vertices
and B previously placed vertices are forbidden, leaving at least
τ−w−B≥A_v+δ_v because A−B≥A_v and d≥w+Δ.
After all forests p has lost at most A predecessors, since it
beats every other core vertex. It still has d predecessors for
its leaves.

### Case 2: maximum outdegree inside L is at most w−1

Write ell=|L|=2w−s+t, where 0≤t≤s−1 by averaging in L.
The other set has h=2τ−1−t vertices. The score count above now bounds
the total number of wrong-way cross arcs L→H by ht/2.

Call v in L rich if its total indegree is at least τ+s. Its internal
indegree in L is at least ell−w, so if v is not rich, the number
of its cross arcs to H is at least

    h − (τ+s−1 − (ell−w)) = τ + r − s.

This is at least τ. The number of nonrich L vertices is therefore
at most t (and strictly below t when t>0, because h<2τ).
Thus at least ell−t=2w−s≥2r vertices are rich. Choose an r-outstar
p→q_1,...,q_r inside these rich vertices.

Each q_i has at least τ+s−(ell−1)≥τ−2r−s+2 predecessors in H.
We want each satellite x_j to use a distinct such predecessor
of its specified q_i, with internal indegree in H at least W.
The deficiency from internal degree τ−1, summed over H, is exactly
ht/2. Each vertex in H whose internal indegree is below W
contributes at least τ−W to that sum. Under the alternative conditions τ≥4w−4 and τ−W≥2s
there are fewer than τ/2 such vertices, since
ht/[2(τ−W)]<τ(s−1)/(2s)<τ/2 for s>1, and none for t=0.
As τ≥4w−4, each q_i therefore has at least s eligible H predecessors,
enough to assign all s satellites greedily even when their destinations
differ. The numerical step can instead use the exact sufficient
ratio for every possible t:

    τ−2r−t+1 − floor((2τ−1−t)t/[2(τ−W)]) ≥ s,

with d≥w+Δ and τ>W, which may make the theorem applicable with
less slack on a particular parameter tuple.

For the main simple hypothesis d≥ceil(8w/3)+Δ we have
τ−W≥(8/3)w−s+1≥(13/3)s+1. The same deficit calculation leaves
fewer than (3/13)τ bad H vertices. Hence every rich q has at least
(10/13)τ−2r−s+2 eligible H predecessors, and τ≥(8/3)w gives
(10/13)τ≥(80/39)w≥2w. Again there are at least s choices at
each head. Thus all subsequent placement works under the main
hypothesis as well.

Embed all satellite forests first, wholly within H. At a satellite,
at most s−1 other core vertices occupy H, and the previously placed
satellite forests consume mass B≤A_X−A_v. Its remaining predecessors
are at least W−(s−1)−B≥A_v+δ_v. Then place the q_i forests using
their high total indegrees and the same τ−w−B bound as in Case 1.
The p image is rich, and it beats all selected q_i. Even allowing
all s satellites and all A other vertices to be its predecessors,
at least (τ+s)−s−A=d predecessors still remain. This finishes
the proof for many satellites.

For s=1 the same arguments in Case 1 need only d≥r+1+Δ.
In Case 2, ell=2r+1 and t=0, so L is regular, H dominates L, and
H is regular of internal indegree τ−1; equality follows directly
from its size 2τ−1 and each total indegree being below τ.
Every L vertex has indegree (2τ−1)+r≥τ+1. Take an r-outstar in L
and any x_1 in H. Its forest can be placed first within H since
τ−1≥A_X+Δ_X. Then the ordinary q_i bounds work, and the rich
p vertex can afford both x_1 and the A remaining possible
predecessor losses. There is no need for a rooted bound on the
entire original satellite component.

## Relevance and primary comparisons

For example, let r=s, fix d=6s, direct all s satellites to one q,
and allow arbitrary signed tails with total mass A≤floor(s/3).
Then Δ≤floor(13s/24)≤floor(2s/3)=d−ceil(8w/3),
so the theorem guarantees a saving s in host
size relative to 2n−3, with s proportional to n. There are at
most A+2 nonleaves: before adding tails only p and the satellite
head are nonleaves; every new active core vertex corresponds to
at least one nonempty tail component that contributes a leaf.
This family can keep a distinguished outward leaf at p. It is
not restricted to diameter four or bounded-size attached tails.

[Ai–Lian, arXiv:2608.11667](https://arxiv.org/abs/2608.11667)
give the general bound ceil((18n−23)/7), and 4n−2ell−4 for
non-bi-arborescences with ell leaves; their bi-arborescence
bound is 2n−2. These stated bounds do not give the shorter
host in this theorem's highly leafy example.
[Kühn–Mycroft–Osthus, arXiv:1010.4430](https://arxiv.org/abs/1010.4430)
prove 2n−2 for every sufficiently large order, with sub-2n
phenomena in some additional regimes (e.g. their almost-regular
case with a nontrivial core); we do not claim to replace that
general proof or match each of its specialized bounds.
[Benford–Montgomery, arXiv:2207.06384](https://arxiv.org/abs/2207.06384)
give asymptotic improvements based on leaves or low maximum degree.
For the exhibited family ell≥n−A−2, so their leaf-only
(1+alpha)n+ell sufficient count cannot by itself yield 2n−3−s.
This is an independently proved restricted theorem, with neither
historical priority nor an optimal bound asserted.

The exact controls exhaust all 32,768 labeled hosts on six
vertices for the least one-satellite test (n=5, r=s=1, d=2).
They construct actual embeddings with arbitrary signed small
tail components in larger seeded and adversarial hosts. The
adversarial family includes near-score-equality splits for each
legal t, cross arcs in the wrong direction and nonrich high-score
vertices, and satellites distributed over multiple heads.
All witnesses are checked directly against host arcs, and the
tail injections are generated by a separate literal search.
The proof is analytic and does not depend on these controls.
No general Sumner, unrestricted tree claim, or Lean claim follows.
