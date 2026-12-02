# Cut packing outside a longest terminal path in an exact-five pole

Work in the minimum-order unmatched disconnected exterior setting
of the [preceding order-125 exclusion](../erdos-gyarfas-unmatched-127/PROOF.md).
Let H be a biconnected exterior pole of order n, with other pole of
order m, and minimum counterexample order N=2(n+m)+13. Assume H
has exactly five distinct terminal path lengths, and 3n<N, as in
the [earlier all-order route-shape result](../erdos-gyarfas-unmatched-127/STRUCTURE.md). This applies to the
smaller pole automatically, and to the larger when n<2m+13.
Write D={4,8,16,…}. Fix a longest terminal path P of length L,
labelled 0,…,L, and its four positive deficits
Δ={L-s:s is another actual terminal length}. As previously proved,
S is not a five-term arithmetic progression, at most three
pairwise disjoint shortcut-ear intervals are possible when the ears'
internal vertices are distinct, and
|Δ_even|≤3 (≤2 when L is odd). There are at most 48 chords of P
(36 when L is odd).

An outside component is a connected component of H−V(P). Its
boundary edges have one endpoint on P and one in that component.
Call a P-avoiding ear *a power ear* if its length is a positive
power of two at least 2. This definition includes a two-edge ear;
the forbidden cycle set D still starts at 4. Any power ear must
be strictly shortening: if it is longer than its route arc it
lengthens P; if it is equally long, it and that arc form a
forbidden cycle of twice its length. Hence its interval deficit
is positive and belongs to Δ.

## 1. Obtaining literal power ears from boundary edges

First take an outside component Q of order h with exactly two
boundary edges. Their endpoints on P are different, since
otherwise deleting their common endpoint would separate Q.
Their endpoints within Q are different too: if both coincide
at u and Q−u is nonempty, deleting u separates Q−u; if Q
is a singleton, its full degree would be two, less than three.
Both internal boundary vertices have degree at least two
in Q, and every other vertex degree at least three. If either
boundary vertex had degree at least three in Q, there is at
most one deficient vertex. Take Q directly, or double at
just that degree-two vertex. All cycles in the double stay
within one copy; size at most 2h−1<N (use h<n and the
formula for N). This would contradict minimality. Thus Q
is itself a simple dyadic-free two-pole, with exact degree-two
ports; this argument does not assume Q biconnected.

Join those two ports by a new length-two path, then double at its
sole midpoint degree defect. This is simple, minimum degree
three, and has order 2h+1<N. A dyadic cycle stays in one macro
copy and cannot be inside Q, so it uses the length-two path
and an actual simple portal path of Q. Replacing the two added
edges by the two original boundary edges gives an actual power
ear of that same dyadic length. Along both sides the ear
has two distinct endpoints on P and all its other vertices
in Q.

If Q has three boundary edges with distinct endpoints inside Q,
attach a fresh degree-three vertex to those three inside
endpoints. The result is a simple graph of minimum degree at least
three and order h+1<N. Its required dyadic cycle uses exactly
two of the new incident edges. Replace those two edges by the
corresponding boundary edges. If they end at the same P vertex,
this already makes a simple dyadic cycle in H, impossible.
Otherwise they give a true power ear between two distinct
P vertices.

Finally, whenever two boundary edges of Q share an **inside**
endpoint (any total boundary size), their P endpoints are
distinct by simplicity. Their concatenation is a two-edge
power ear, and it must be strictly shortening as above. Thus
every component with two or three boundary edges, and every
component of any size boundary with a repeated inside endpoint,
supplies a power ear. Distinct components give ears with
disjoint internal vertices. No claim is made for four or more
edges with all distinct inside endpoints.

## 2. A general bound on independent power ears

Take any family of power ears with pairwise disjoint internal
vertices in H. All have positive deficits and no four of
their closed intervals are pairwise disjoint: four
independent replacements either produce six distinct terminal
lengths or produce the excluded five-term progression if
all four decrements are equal. Greedy interval stabbing
consequently gives at most three points hitting every
interval. Assign each ear to one point that hits its interval,
and group within that point by its positive deficit
δ∈Δ (at most four groups).

Within one group, no two intervals can be nested, including
strict nesting, one common endpoint, or equal intervals.
Indeed, let the outer interval have span d_o and ear length
k_o=d_o−δ, and the inner interval span d_i and ear length
k_i=d_i−δ. The two ears and the portions of the outer arc
not in the inner arc form a simple cycle of length
k_o+k_i+d_o−d_i=2k_o∈D. When one or both endpoints
coincide the corresponding connector arcs have length zero;
the ears still have disjoint interior vertices and form a
simple cycle. Therefore the starts are distinct, and in
start order the ends are strictly increasing.

Let [a,b] be the first interval. For every other [c,d],
we have a<c≤b<d because both contain the selected point.
Use the first ear, the backwards route from b to c, and the
second ear, continuing forward afterwards. This is a simple
terminal path, including c=b (the backwards piece then
has length zero). Writing t=b−c, its deficit from L is
2δ−2t, a nonnegative even value in {0}∪Δ_even. The starts
c are distinct and each gives a distinct t, hence a distinct
deficit. There are at most 1+|Δ_even| later ears and
at most 2+|Δ_even| ears total in a group. A family has
therefore at most

    3 · 4 · (2+|Δ_even|) ≤ 60 ears (48 if L is odd).

This bound applies to **any** such family of literal power
ears, not just to boundary components. In particular the
union of classes in §1 contains at most that many outside
components. All other outside components have at least four
boundary edges, with distinct inside endpoints.

## 3. Sharper bound for exactly-two-edge components

Suppose a two-edge outside component Q also fits
4h+1<N. The [earlier three-term tile lemma](../erdos-gyarfas-five-length-blocks/PROOF.md) implies that its
portal spectrum has at least three distinct lengths and is
not a three-term AP. The proof of that lemma uses only local
minimum degree, simplicity and dyadic avoidance, and the
two-copy +1,+3 and three-copy ring sizes and offsets. It
does not use biconnectivity of the tile. In particular it
applies to this Q. Any two such components with disjoint
attachment intervals would realize, by independent
replacements, a translate of the sum of their actual
portal spectra. That sum has cardinality ≥6: if both have
three, equality at five would force both spectra to be
common-step APs by the monotone lattice path argument;
otherwise the cardinality bound is immediate. No individual
alternative need be strictly shortening here: the
replacements are always simple and never lengthening, and
only distinct sums matter.

Thus their intervals are pairwise intersecting, and closed
intervals have a common point. Choose a power ear from each
eligible component and use §2 with just this one stabbing
point. There are at most 4(2+|Δ_even|)≤20 eligible
components (16 if L odd). At most one two-edge component
fails 4h+1<N: two disjoint such components would together
have at least (N−1)/2=n+m+6 vertices, more than H. For
the smaller pole, none fails since h<n≤m. Consequently
the count with exactly two boundary edges is at most 21
(17 if L odd) in general, and at most 20 (16 if L odd)
in the smaller pole.

As a corollary if every outside component attaches by exactly
two edges, then L+1≤2·48+2·21=138 (106 for odd L,
using 36 chords and 17 components). The smaller-pole caps
are 136 and 104. More generally a path with L+1>138
has at least L+1−138 boundary incidences into components
with more than two boundary edges, with the corresponding
odd-L improvement. These inequalities count ≥1 necessary
non-backbone incidence at every vertex of P, including its
degree-two terminals, and require no bound on the *orders*
of the outside components. No full exact-five obstruction,
graph witness, or full-conjecture/Lean claim is made.
