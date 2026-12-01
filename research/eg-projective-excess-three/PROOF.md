# Three units of large-face excess in projective cubic maps

**Theorem.** Every finite simple connected cubic graph
polyhedrally and cellularly embedded in the projective plane, with
all facial lengths at least five and
`R = sum_{d>=7}(d-6) <= 3`, has a simple cycle of length 8 or 16.
There is no order or edge-width condition. FOUNDATION.md and
TWO-HEPTAGONS.md give the cases R<=2; here we handle R=3.
This is not the unrestricted Erdős–Gyárfás conjecture.

For context, [Culus, arXiv:2610.26403v1](https://arxiv.org/abs/2610.26403)
handles cubic projective embeddings of face-width at least 3 and
edge-width at least 48, allows unrestricted face degrees, and
guarantees a contractible cycle of length in {4,8,16,32,64,128}.
The result here has a different hypothesis (bounded facial excess)
and guarantees length 8 or 16 without the edge-width cutoff. No
literature-priority claim is made.

Assume there is no 8- or 16-cycle. Use the simplicial dual D and
the disk patch and collar rules from FOUNDATION.md. Write P and H
for degree-five and degree-six vertices, and B for larger vertices.
There are nine P by Euler; they are independent, because adjacent
pentagonal faces give a simple 8-cycle. No octagon is possible, so
the other face types are either a single nonagon or three heptagons.

Recall that every contractible nonfacial triangle contains a B.
Given an essential triangle C, define near as its closed
neighborhood and far as the rest. If the sum over its vertices of
`degree-6` is e, the respective bounds are `|N[C]|<=9+e` and
`|N[C] outside C|<=6+e`, by the same six facial incidences as in
FOUNDATION.md (including a contribution -1 for any P on C).
Any other essential triangle intersects C. An H touching a B
is dirty, otherwise clean. Every far clean H has three H neighbors
each with precisely two P neighbors. These supports are distinct
across all far clean H. They must be outer-near (i.e. near outside C)
or dirty. If no essential triangle exists we may take N[C] empty.
A dirty H with no P neighbors is called sterile; it cannot be a
support. Each H can have at most three P neighbors, by independence
in its six-cycle link.

## Single nonagon

Call the nonagon X. An induced three-face path with degrees
(9,5,6) gives simple boundary length `9+5+6-4=16`.
If X sees a P, each H neighbor of X must also see that P, to avoid
this path. There are at least five such H, as an independent set in
X's nine-cycle link has at most four seats. That P's other four
neighbors are too few. So X has no P neighbors. A P that touches
any H neighbor of X would again give the induced three-face path;
thus all dirty H are sterile. All 45 P–H edges require at least
fifteen clean H. Without an essential triangle there are no
supports at all. If an essential C avoids X, there are at most
nine near clean H and at most six supports for far clean H.
If C contains X, its closed neighborhood has at most twelve
vertices and includes X and all nine sterile H, leaving at most
two near clean H and at most two supports. Either way there are
fewer than fifteen clean H, a contradiction.

## Three heptagons: initial rules

A heptagon has at most two P neighbors: an induced star centered at
a heptagon with three independent P has boundary length 16. Thus
there are at least 39 P–H edges. If B1 and B2 are adjacent,
their sets of H neighbors are identical: an H adjacent to just
one would give an induced path of degrees (7,7,6) and simple
boundary length 16. Also, for a heptagon with a chordless link,
one or two P seats always provide an induced edge-plus-isolated
triple of seats having colors HHP or BPP. This is an exact
seven-seat check in check.py; there are at most two B seats and
the P seats are independent. With the heptagon center these are
facial triangle-plus-leaf patches of boundary length 16. So such a
heptagon has no P. More generally, if a P-free heptagon has six
or seven H neighbors that are a contiguous path or cycle in its
link, then those H are all sterile. If P vertex p touches H seat
w, then for each cyclic H seat x adjacent to w, the facial triangle
(B,w,x) together with p would be a forbidden triangle-and-leaf
unless p sees x. Propagation along the H path or cycle gives
p more than five neighbors. This propagation does not require
a chordless link.

## No contractible separator

Suppose there is a contractible nonfacial triangle C. Choose
one whose actual triangular disk in the projective plane is
inclusion-minimal. The disk's collar length S is at least seven.
Indeed S>=6 by the collar lemma. For S=6 the interior-induced
graph has the maximal planar edge count, so its outer triangle
gives a strictly inner nonfacial triangle; the only exception
would have just three interior vertices of total degree 12,
below the minimum 15. The complementary side, interpreted in
the lifted sphere, has collar length at least six. If at most
one boundary vertex is a heptagon, the two lengths sum to
at most 13. The all-small case is already excluded by the collar
lemma. Type (7,6,6) always gives an 8-cycle by the mixed-collar
argument of TWO-HEPTAGONS.md (which uses only min degree 5 and
those boundary degrees). Type (7,6,5) has length six on both sides,
contrary to minimality. Two P on C are impossible. Consequently
C has at least two heptagons on its boundary.

If all three are on the boundary, any interior H touching a
boundary heptagon sees all three, by equality of the H-neighbor
sets. Such a vertex triangulates the disk into three smaller
triangular disks. At least one must be nonfacial (otherwise the
interior H has degree three), contrary to minimality. Thus
the interior attachments are all P, and the independence of P
bounds each boundary link path to at most one interior seat.
That contradicts S>=7.

Suppose exactly two heptagons B1,B2 lie on C. Any interior H
touching either must see both, hence must be the sole interior
facial third vertex of B1B2; otherwise that triangle would be
a strictly smaller separator. Thus at most one H, and at most
the one remaining heptagon, are available among the interior
seats at either boundary heptagon. If the seat count is >=4,
both these vertices must occur because P are independent.
The interior H and interior heptagon are adjacent, since the
interior heptagon sees the boundary heptagon and hence shares its
H neighbors. They must be consecutive in the interior link path;
otherwise their triangle with the boundary heptagon would be a
strictly smaller nonfacial triangle in the disk. With independent
P and just two consecutive non-P seats, the only path of length
at least four seats has type P,H,B,P or P,B,H,P. But then neither
end is H; this contradicts that H is the facial third vertex of
the B1B2 boundary edge. Hence both boundary heptagons have at most
three interior seats on the actual disk side.

The remaining collar arithmetic for types (7,7,5) and (7,7,6)
gives an 8-cycle. In detail, for each boundary vertex let r
be its disk-side seat count and s the opposite count. Then
`r+s=degree-2`, all counts positive, the disk width is at
least seven and the far width at least six. Each side has at
most one count equal to one: two such vertices force the same
facial third on all three boundary edges, with their common
interior third vertex then of degree three. If the far width
is six, all its seat counts are at most three, by its maximal
planar interior. With disk-side B counts at most three, the
finite arithmetic in check.py finds on every remaining split
two arcs of total length six between the two rungs of some
boundary vertex. The two rungs complete a simple 8-cycle. This
rules out every contractible nonfacial triangle.

## No adjacent heptagons

Suppose there is an essential triangle C = (B1,B2,H).
If B3 belongs to an essential triangle, it is outer-near
because that triangle meets C. It has at least three near
neighbors (one vertex of C and the two facial thirds of the
connecting edge), hence at most four far dirty H can see it.
No other far dirty H are possible because B1,B2 lie on C.
There are at most eight near H (eleven near vertices include
the three Bs). If h is the H count, the total nonnegative
defect, expressed as `3h - (# P–H edges)`, is at least
`3(h-8-4)` because far clean H each use three distinct
supports with defect one. This bounds P–H edges by 36, below 39.

Otherwise B3 has a chordless link, since contractible nonfacial
triangles have already been ruled out. It is P-free by the seat
check. If it sees both other heptagons, it has five H neighbors
common to all three Bs. That embeds a K_{3,5}, impossible:
a simple bipartite K_{3,5} embedded in RP² would satisfy
`E<=2V-2`, whereas 15>14. The bound follows from Euler and
boundary walks of length at least four (or by capping a regular
neighborhood; K_{3,5} has no bridges, loops, or parallel edges).
Thus B3 has at most one B neighbor and its H path or cycle is
contiguous with at least six seats. Its H neighbors are sterile.
Every nonsterile far H is therefore clean, with at most eight
outer-near possible supports, so there are at most two far H
that see a P. The near H count is at most nine as N[C] includes
B1,B2. At most eleven H can see a P, permitting at most 33
P–H edges, contradiction.

Hence there is no essential C of type (B1,B2,H). If heptagons
B1,B2 were adjacent, each would have at least three H neighbors
(counting at most two P and at most two B). These are common
neighbors, so at least one of their triangles is nonfacial;
an edge has only two incident triangular faces. Neither type
of nonfacial triangle is possible. Thus the B vertices are
pairwise nonadjacent.

## Closure with pairwise nonadjacent heptagons

A heptagon on no essential triangle is chordless, hence P-free,
and all its H neighbors are sterile. Let k be the number of
heptagons occurring on essential triangles. If k=0 all dirty H
are sterile. There are then 45 P–H edges requiring at least 15
clean H. There are no eligible supports if no essential triangle
exists; otherwise for any essential C at most nine clean H are
near and at most two far clean H are supported by the six outer
near seats. Both contradict fifteen.

Suppose k is one or two and fix an essential C through one such
heptagon. The other k-1 heptagons with essential triangles are
outer-near (B are independent), with at least three near neighbors
each. Thus at most 4(k-1) far dirty H can be nonsterile; no far
dirty H touches the heptagon on C, and the remaining heptagons'
dirty H are sterile. There are at most 10-k near H. Sum the defect
over all H except sterile dirty ones; let h' be their number.
Its sum is `3h'-(# P–H edges)`. The far clean H are at least
`h'-(10-k)-4(k-1)`, each with three distinct defect-one supports
within the counted H. Therefore the P–H count is at most
`3(10-k+4(k-1))=18+9k`. This is less than `45-2k`, the
minimum P–H count since the other heptagons have no P.

Now k=3. If an essential C through one heptagon contains a P,
`|N[C]|<=9` since the +1 of the heptagon is canceled by -1
of the P. Three heptagons and one P are near, so at most five
near H and at most eight far dirty H. Counting distinct supports
as before forces at most `3(5+8)=39` P–H edges. But at least
39 are required, and equality forces five near H, making the P
on C the only near P. The heptagon on C cannot then have two P
neighbors, whereas equality in 45 minus the B–P count requires
exactly two P neighbors for each heptagon. Contradiction.

Thus no essential triangle through any heptagon contains a P.
If a heptagon had a P seat in its link, that seat cannot have
a chord, as either type of nonfacial triangle through it has been
excluded. Among the four seats at cyclic distance at least two
from that P, at most one other is P, leaving an adjacent H pair.
These H and P induce one edge and an isolated vertex, even if
other chords are present, and give a 16-cycle patch with the
heptagon. So all heptagons are P-free. Their links are all H,
and their H neighbors are sterile by propagation. Now 45 P–H
edges again require fifteen clean H. Choose an essential C through
one B. It has at most ten near vertices and there are at most
seven outer near supports with no eligible dirty supports, so
at most two far clean H. There are fewer than fifteen clean H,
the final contradiction.

The finite seat and collar claims and numerical inequalities are
checked by exact Python. Topology is a written proof, not Lean.
