# Actual order26 zero-inward deficit18: explicit width8 disjoint closure

Fix p with eight singleton incoming leaves, a genuine designated
outgoing singleton, and every other vertex in outward branches;
target order26, host tournament order49. The inherited width8
universe consists of weighted signed rooted literals, NOT reversal
classes. The prior exact H8 partial packet leaves 793,791,200.
This packet closes 498,722,176 more and leaves 295,069,024.
No full D18, unrestricted order26, or Lean conclusion.

## Sufficient outward queue beta<=24+g

The torso drops the eight p-inleaves and has order18. Let g>=2
be p's outward branch count including the reserve. If a host pivot
has indegree>=8 and outdegree>=beta, where beta is the outward queue
need, seat both signs directly. Otherwise let L have scores<=7,
H the rest. Every H vertex has indegree>=49-beta>=25-g. If the
torso embeds with p in H, at most 17-g other images are p
predecessors, leaving eight available in-seats.

When L nonempty, l=|L|<=15 and at most 7l-choose(l,2) arcs enter
L from H. Some v in L consequently has at least
49-l-floor((15-l)/2)>=34 successors in H. If p is the only source
in T, T is an out-arborescence (the other 17 vertices have all 17
incoming arcs), so fits in 34 H seats by the 2n-2 arborescence
theorem. Otherwise map any actual source x other than p to v.
Its removal splits the torso into components of total17. If
one component use new B17/32; if two or more, sum proper caps≤32
because each cap≤2b−1. Seat them in the H successors of v.
All x arcs hold and p lies in H.

When L empty, every host vertex is in H. If both minimum
semidegrees are≥17, greedily embed the torso. If some host
outdegree≤16, place a target sink (not p) there and seat the
components in its≥32 predecessors as above. If some host
indegree≤16, place a target source there using the exact dual
split; it may be p because every host vertex in this case is H.
These exhaust all cases even when 25−g<17.

Take all exact H8-open rows, subtract earlier signed
source/queue and headpair shares before testing this bound.
Original queue labels alone gain 202,019,225. For the sharper
gain recover each root's possible underlying leaf totals by its
attached leaf count, visible children and hidden capped degree
consistent with the pinned old cap label. The largest compatible
leaf count gives a uniformly safe improved integral weighted
Dross–Havet cap. Exact new gain 207,391,786; remaining 586,399,414.

## Sole16: outward original-leaf repair

The torso is p→q with the attached B16 and p's reserve z.
A B16 original nonroot leaf is a degree-one vertex of the
underlying B16, excluding q. It is outward iff its neighbor
points to it. q-in-only means every B16 neighbor points into q.
In the second case q has exactly one outgoing child, a singleton
x; all other q branches point into q. Either case is universal
when at least three original nonroot leaves of B16 are outward
(including x when present).

All constructions choose p of ambient indegree≥23. Its known
distinct torso successors are q,z, so at most 15 of the 17 other
torso images consume p predecessors. Thus after any successful
torso completion all eight p-inleaves fit. Fix notation H_a for
ambient indegree≥a and A=H_32 for possible bad-out parents.

### q-in-only

If |H_29|≥4 choose transitive p→q→z, p→z within it. (A vertex
with two induced successors exists, then orient their arc.)
q retains ≥28 predecessors after p; its forest mass15 has
cap sum≤28 by B15/28 or the sum of two or more proper caps.

Otherwise |A|≤3. If |A|=3 and A transitive, take its top as p
and the other two as q,z. If A is cyclic and some p in it has
ambient outdegree≥2, take its internal successor q and other
ambient successor z. If all A have ambient outdegree≤1, A is
cyclic and has no external successors; all 46 outside dominate A,
so their ambient scores average22.5 and one such p has at least23.
Choose distinct q,z in A. In all |A|=3 cases q has score≥32
and loses at most two predecessors to p,z, enough for the full
inward forest.

For |A|≤2 the complete m<=25 zero-side peeling in PROOF-H7.md
handles hosts of that maximum indegree. Otherwise choose p→q
with p≥23, q≥26 and p having ≥2 successors. If |H_26|≥4 take
p with two induced successors q,z. Else choose a maximum q of
score m≥26. Writing b=|H_23|, sum ambient scores:
1176≤22·49+3b+3(m−25), so b≥58−m. After excluding q and its at
most 48−m successors, q has ≥9 H_23 predecessors. At most three
host vertices have outdegree≤1 by induced averaging, so choose
one such predecessor p with ≥2 successors and z distinct q.
Trim three outward original nonroot leaves. None can be a
q-in job root, since such a root is either nonleaf in B16 or is
a singleton pointing into q. Remaining q-in mass12 fits in
22 compatible seats (B12/22 or at least two smaller jobs).
q's predecessor pool after excluding p,z and all at most two A
has ≥22 positions. Every retained parent of a trimmed outward
leaf has ambient outdegree≥17, so all repairs succeed with at
most sixteen competing occupied torso images at any step.
Then restore the eight p-inleaves.

### One q-outleaf x

If |H_28|≥4, choose the four-vertex fork p→q→x and p→z within
H_28. To see that every T4 contains it, use maximum-outdegree p.
If degree3 choose q→x among successors and the last successor
as z. If degree2 some successor beats p's sole predecessor:
otherwise that predecessor beats the other three, impossible.
Use this arc as q→x, reserving the other p-successor. q loses
at most p,z from its predecessors (x is a successor), leaving
≥26, enough for q-in mass14.

Otherwise |A|≤3. If |A|=3 and A transitive, its top a with
ambient outdegree≥3, if available, can take q as the middle
(a's nonsink successor); choose any q-successor x, then z a
p-successor outside {q,x}. If a has ambient outdegree exactly2,
both successors are in A and all outside beat a. The outside
46 have ambient indegree average at least22.5 from their own
arcs, so some p≥23 points to q=a. That p is outside A, hence
has≥17 outgoing choices; after picking q-successor x choose
z distinct from q,x. For cyclic A, a tail p with ambient out≥3
likewise takes its internal nonsink successor q, chooses x, and
reserves z distinct q,x. Otherwise each A vertex has at most
one external successor, so there are at most three A→outside
arcs. At least three outside vertices have ambient indegree≥23:
their sum≥1035 from internal arcs and outside score≤31, so
1035≤22·46+9h. Some outside eligible p beats a q∈A, since the
opposite would require at least nine A→outside arcs. q is
nonsink, choose its x and reserve z distinct q,x from p's at
least 17 outgoing choices. In all these A=3 cases q has ambient
score≥32, enough for the entire q-in forest.

For |A|≤2, use the preliminary p≥23,q≥26 fork from the earlier
four-case proof in PROOF-H7.md. For clarity, plentiful H_26
uses the actual T4 fork above. With no terminal, m<=25 is the
earlier peeling case; otherwise at most three scores exceed25
and the same 1176≤22·49+3b+3(m−25) gives ≥9 high q
predecessors. Pick p with ≥3 successors (at most five total
have out≤2), choose x among q successors and reserve z distinct
q,x. If a terminal exists, remove it for score working.
Only at most two remaining vertices exceed25. For working
m≥26, 1128≤22·48+3b+2(m−25), giving q at least
ceil((m−22)/3) eligible p predecessors. If m≤45 all working
vertices have ambient out≥3; if m=46 or47 there are ≥8
candidate p and at most five low-out. Use terminal as x and
choose distinct z. Working m25 can choose p≥23 in the
predecessors of maximum q since b≥24 and q working out22.
Take terminal as z and any working q successor as x; at least
24 predecessor seats remain after excluding p, all good-out.
Working m24 is already handled by the earlier working-peel
proof in the same packet. These alternatives cover every host.

Now trim two outward original nonroot leaves other than x.
They are again in q-in branches and cannot be their roots.
The remaining inward mass12 has cap sum≤22. Excluding p,z
and the at most two A leaves ≥22 good-out q-predecessor
seats; x is a q successor and never consumes one. All trimmed
leaf parents therefore have ambient outdegree≥17. Restore
them individually before the eight p-inleaves.

## Exact new disjoint sign count

Every signed rooted B16 completion has I inward original
nonroot leaves and l−I outward ones, with l the recorded
attached rooted leaf count. New outward repair applies if
I<3 and l−I≥3. Count its overlap with earlier capped q-in
queue substitution using the same joint signed negative
multiset DP, then subtract exactly. Omit all rows accepted
by the new full B17 queue stage itself. Exact directions
and capacities yield gains 238,607,729 q-in only and
52,722,661 q-one-out, total 291,330,390. The remaining
295,069,024 are solely 1+15 (31,813,837) or 16 (263,255,187).

The order17/32 mathematical prerequisite is pinned to source
archive SHA f29a924a599a417a739bf2282ddb45e9564fd6fa8092dbe13852b29159b3dd0e.
For the arborescence input see [Havet–Thomassé, Theorem 3](https://www-sop.inria.fr/members/Frederic.Havet/publi/median.pdf).
