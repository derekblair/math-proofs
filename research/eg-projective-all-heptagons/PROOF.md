# Projective cubic maps with faces of sizes five, six, and seven

**Theorem.** Every finite simple connected cubic graph
polyhedrally and cellularly embedded in the projective plane
with face sizes in {5,6,7} has a simple cycle of length 8 or 16.
There is no bound on the number, adjacency, or total excess of
heptagons, and no bound on order or edge-width.

This is a facial class, not the unrestricted Erdős–Gyárfás
conjecture. For comparison, [Culus](https://arxiv.org/abs/2610.26403)
allows arbitrary face sizes with face-width at least 3 and
edge-width at least 48, and obtains a contractible cycle of
power-of-two length between 4 and 128. No priority is claimed.

Assume no simple cycle of length 8 or 16. Work in the geometric
dual simplicial triangulation. Write P,H,B for dual vertices of
degrees 5,6,7 respectively; write b for the total B count.
Euler's formula gives exactly 6+b vertices P. Adjacent P give a
simple primal 8-cycle, so P are independent. No B can have three
P neighbors: the induced star on the heptagon and three pentagons
gives a disk boundary of length 7+5+5+5−6=16. If two B are
adjacent, every H neighboring one must neighbor the other:
otherwise an induced three-face path gives boundary length
7+7+6−4=16. These gluing rules are proved in FOUNDATION.md.
Thus each connected component of the subgraph induced by the
B vertices has a common H-neighbor set.

## Saturation of a large heptagon component

Fix a B component of order m and let h be its common H count.

If h=0, any P touching the component has every neighbor in that
component. Indeed, in the link cycle at this P, each neighbor
consecutive to a B already in the component is also a neighbor
of that B. It cannot be P (P are independent) or H (h=0),
hence it is another B in the same component. Propagating both
ways around the link proves the claim. The union of the
component and its incident P then has no edge to any vertex
outside; it must be the entire connected dual. This contradicts
5(6+b) P–B incidences versus at most 2b by the heptagon P cap.
So h is positive.

If h>=3 and m>=5, the component together with three of its H
neighbors contains K_{5,3}. That graph cannot embed in the
projective plane: a simple bipartite K_{5,3} embedded there
would have at most 2V−2 edges, less than its 15 edges for V=8.
This standard Euler bound holds for the possible noncellular
embedding as well: cap a regular neighborhood to obtain a
closed surface of Euler characteristic at least one, and use
that all facial walks have length at least four.

Now suppose either h=1 or h=2 with m>=5, and let S be the
subgraph of the dual induced by the B component and its common
H. Every H has degree six, so m<=6. If h=1, a B has at least
four B neighbors (it sees at most two P), hence m>=5. The
number of edges of S is at least 2m+m=3m, which equals
3|V(S)|−3. If h=2 and m is 5 or 6, each B has at least
three B neighbors, so S has at least ceil(3m/2)+2m edges,
again equal to 3|V(S)|−3. Here the count is tight only if
there is no edge between the two H. In both cases the
projective simple graph bound forces equality, and every
triangle of S has at least two B.

For clarity, equality forces the given embedding of S to have
only triangular disk faces, not just the abstract graph to
admit such an embedding. Lift S to the sphere via the
projective double cover. S is connected as it contains its
connected B component and every common H. If its lift were
disconnected, the two components would each be a degree-one
copy of S in the sphere, violating the planar bound for
3|V(S)|−3 edges. Its connected simple lift has the maximal
planar edge count, exactly 3|V(lift)|−6, and hence every face
of this spherical embedding is a triangular disk. Each
triangular disk is exchanged with another one by the deck
involution, since a permutation of three vertices cannot be
a fixed-point-free involution. It projects injectively: its
vertices cannot identify because any pair of them is joined
by an edge and S has no loops, and the interior of each
face disk has disjoint deck-image interior. The regions of
the complement of S downstairs are therefore the projected
triangular disks.

If any such disk has interior vertices of the full
triangulation, each boundary B has a positive number of
interior neighbors there. All such neighbors are P: every
B-neighbor belongs to the same component and every H-neighbor
was included in S. Since P are independent, the path of
interior-neighbor seats in the boundary link has length at
most one seat. Thus the two boundary B each have exactly one
interior attachment. They are joined by an edge; its facial
triangle on the disk side makes their two unique interior
neighbors the same vertex x. The two other boundary edges
then also have facial third x. The three fan triangles fill
the disk: their union is an embedded disk with precisely the
original triangular boundary (or read the link at x, which
already contains the three-cycle on the three boundary
vertices). Consequently x has degree three in the full
triangulation, impossible. Thus no triangular disk of S
has extra vertices. This makes S the whole triangulation
despite the positive number 6+b of P, a contradiction.

We have proved that every component has at most four vertices,
with at least three common H except possibly h=2. If h=2,
the minimum B-neighbor count is three, so the only such
component is K4. In particular, this proves the component
condition of the result below rather than assuming it.

## No contractible separating triangle

Choose, if present, a contractible nonfacial dual triangle
whose actual triangular disk is inclusion-minimal. Its disk
collar has length at least seven: at length six the
interior-induced graph has the maximal planar edge count and
its triangular outer face gives a strictly inner separator,
as in FOUNDATION.md. The all-small, (7,6,6), and (7,6,5)
types are impossible, by FOUNDATION.md and the mixed collar
argument of TWO-HEPTAGONS.md. Thus at least two boundary
vertices are B.

If there are three boundary B, any interior H touching one
sees all three, and subdivides the disk into three triangular
disks. All three cannot be facial as that would make the
interior H degree three, contradicting minimality. An
interior B adjacent to a boundary B would share its H set,
but its H must lie in the disk closure, and none there see
the boundary B. That is impossible because every heptagon
component has positive h. Thus the only interior attachments
to the boundary are P, at most one neighbor per boundary
vertex by independence, contradicting collar length at
least seven.

If there are two boundary B, at most one interior H attaches
to either: any such H touches both, and would give a smaller
separator unless it is the single facial third of their
edge on the disk side. An interior B attaching to either
boundary B would have at most two H, since all its common
H must be in the disk closure and neighbor the boundary B
(at most one boundary H and at most one interior H). Its
component is therefore K4. The remaining interior B of
that K4 is adjacent to the given interior B and cannot lie
outside the disk, or on its non-B boundary vertex. Both
interior B of the K4 would be common neighbors of the
boundary edge and would both need to be its unique interior
facial third by minimality. Impossible. Thus the two
boundary B have only P and at most one H as interior
attachments; each has at most three interior seats. The
(7,7,5) and (7,7,6) collar check in EXCESS-THREE.md yields
an 8-cycle in this case. This excludes all contractible
nonfacial triangles.

## Component localization and hexagon defects

Every nonfacial triangle is now essential. An isolated B
(i.e. one having no B neighbor) is P-free by the Möbius
link argument in EXCESS-FOUR.md: two disjoint-ended
essential chords interleave, P seats see at most four
other seats, and the exact seven-seat check then gives a
forbidden facial-or-Möbius triangle-plus-leaf if any P
seat occurs. Hence all seven neighbors of an isolated B
are H, with no P neighbors of their own by propagation
around that B link (EXCESS-THREE.md). Such H are called
sterile.

If all B are isolated, the independent-heptagon argument
of EXCESS-FOUR.md already concludes the proof. Otherwise
each nontrivial B component admits an essential triangle
of type BBH. If there are at least three common H, an edge
of the component has a nonfacial such triangle because
it has only two incident triangular faces. For the K4
with two common H, if all BBH triangles were facial,
the three B seats in each of its B links would each have
to be flanked by both the same two H seats, impossible
in a cyclic link.

Fix an essential C of type BBH from the first nontrivial
component. An essential BBH from any other component
must meet C, and can do so only in C's H vertex, as
there are no shared B. Therefore all B of nontrivial
components see that H and lie in N[C]. Write k for the
number of nontrivial components and t for their total
order; thus t>=2k, and also t<=6 since the H has degree
six. At most eleven vertices are near (in N[C], using
the six duplicate attachments in FOUNDATION.md), and
at most 11−t of them are H. The common H set of the
first component lies entirely near, since every one
touches the two B of C. Each other nontrivial component
has at most four far common H: any of its B has C's H
as a neighbor, and the two distinct facial third vertices
along that edge are near, giving at least three near
neighbors. Since isolated B have sterile H neighbors,
there are at most 4(k−1) far dirty H that are nonsterile.

An H is clean if it sees no B, dirty otherwise. Each H
has at most three P neighbors. Sum the hexagon defect,
three minus the P-neighbor count, over H except sterile
dirty ones. If the number counted is h', this sum is
3h'−(# P–H). Each far clean H uses three distinct H
supports of defect one, and every support is counted.
This is the support lemma of FOUNDATION.md: every
triangle through a far clean H is facial, its link must
alternate, and two P seats can flank at most one such
H in the link of a support. Hence
```
#(P–H) <= 3((11−t)+4(k−1)) = 21−3t+12k.
```
On the other hand, there are 6+b independent P of degree
five, and only the t nonisolated B can account for any
of their edges, at most two each. Thus
```
#(P–H) >= 30+5b−2t >= 30+3t.
```
The lower end exceeds the upper by at least 9+6t−12k>=9.
This contradiction proves the theorem.

## Check scope

`python3 check.py` checks the new finite edge-saturation and
defect arithmetic. The other four checkers replay the earlier
finite collar and colored-link claims. The topological arguments
remain written proofs, not Lean formalizations; no external
census or solver is needed.
