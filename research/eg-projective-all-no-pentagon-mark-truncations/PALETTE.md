# Partial truncations with a heptagon adjacency restriction

Let G be a finite simple connected cubic graph polyhedrally and
cellularly embedded in the projective plane, with all faces of
sizes 5, 6 or 7. Mark a subset of its vertices, replacing each
marked vertex by a triangle whose three distinct attachment
vertices receive the three incident edges.

**Theorem.** The resulting graph has a simple cycle of length 8
or 16 in either of these two classes.

1. No marked vertex lies on a pentagonal face, and the heptagon
   adjacency graph has no simple cycle of length 3 or 6.
2. Pentagons are pairwise nonadjacent, and the heptagon adjacency
   graph has no simple cycle of length 3, 5 or 6. There is no
   restriction on the choice of marks in this case.

Face adjacency means sharing an edge of the untruncated core.
The forbidden cycles in the heptagon adjacency graph are simple;
they are not required to be induced. In particular a heptagon
adjacency forest suffices in both cases, and the theorem imposes
no bound on its component size or order. The core order, the
number of heptagons, and edge-width are unrestricted.

This is a restricted-family extension, not the unrestricted
Erdős–Gyárfás conjecture. The only prior case used is that a
polyhedral projective cubic 5/6/7 map has an 8- or 16-cycle
without any truncation. We use the verified proof in
`Peter-EG-RP2-All-Heptagons.tar.gz`, SHA-256
`2ebc7bc2e7dbfd5995922994f1a393fc34a712cdeec0d2544985479341d306d3`;
the case of a nonempty mark set below is self-contained.

## Marked face and endpoint palette

For a simple core cycle of length d containing m marked
vertices, its lift has every integer length from d+m to
d+2m: independently replace the entrance-to-exit transition
at each marked vertex by a one-edge or a two-edge path in
its triangle. Paths at distinct marked vertices are disjoint,
so these are simple cycles.

Suppose no lift gives 8 or 16. For a core face of degree d,
write `P_i,H_i,B_i` for d=5,6,7 respectively, where i is the
mark count on its simple boundary. The surviving single-face
states are
```
P0 P1 P4 P5    H0 H3 H4    B0 B2 B3 B4.
```
For two adjacent faces of degrees d and e, marks i and j,
and exactly a marked endpoints on their common edge, the two
facial disks meet along exactly that edge, by polyhedrality.
Their simple union boundary has length d+e−2 and mark count
i+j−a. Thus the adjacency can survive only if
```
a ∈ {0,1,2},  a ≤ min(i,j),  2−a ≤ min(d−i,e−j),
[d+e−2+i+j−a, d+e−2+2(i+j−a)] avoids {8,16}.
```
These predicates give the entire necessary pair table below.
Each item `X:{...}` lists the set of allowed marked endpoint
counts a for a neighbor of type X. There are no other
surviving neighbors. This is an upper relaxation of
possibilities, not a claim that every adjacency occurs.

```
P0   P1:{0} H0:{0} H3:{0} B0:{0} B2:{0}
P1   P0:{0} P1:{0,1} H0:{0} H3:{1} B0:{0} B2:{1}
P4   B4:{1}
P5   B4:{2}
H0   P0:{0} P1:{0} H0:{0} B0:{0} B2:{0}
H3   P0:{0} P1:{1} H4:{0} B3:{0} B4:{0,1}
H4   H3:{0} H4:{0,1} B2:{0} B3:{0,1} B4:{0,1,2}
B0   P0:{0} P1:{0} H0:{0} B0:{0}
B2   P0:{0} P1:{1} H0:{0} H4:{0} B3:{0} B4:{0,1}
B3   H3:{0} H4:{0,1} B2:{0} B3:{0,1} B4:{0,1,2}
B4   P4:{1} P5:{2} H3:{0,1} H4:{0,1,2}
     B2:{0,1} B3:{0,1,2} B4:{0,1,2}
```

The geometric dual is simple because two distinct primal
faces share at most one edge. At each degree-three core
vertex, the three distinct incident faces are pairwise
adjacent: the three facial sectors lie between consecutive
incident edges, so each pair of sectors shares one of the
three incident edges. The faces are distinct because every
facial boundary is a simple cycle. Consequently distinct
neighbors across consecutive edges of a face are themselves
adjacent; and all neighbors across the edges of one face
are pairwise distinct by simple duality. This fact will
supply the short heptagon cycles.

Since a 4-marked pentagon has an edge with two marked
endpoints, P4 is impossible (its only allowed endpoint
count is one). On an H3 no edge has two marked endpoints;
three marks on a six-cycle must therefore alternate, so
all its edges have exactly one marked endpoint. Type B2
also has no edge with two marked endpoints, and so both
edges at each marked corner of a B2 have exactly one
marked endpoint. These face-word facts and the full pair
table are independently checked by `check-palette.py`.

## Class 1: no mark on a pentagon

Only type P0 occurs among pentagons. An H3 must meet B4
on all six edges, since P1 is absent and no other mixed
contact is permitted in its row. These are six distinct
B4 neighbors, consecutively adjacent by cubicity, including
the last and first. They form a simple 6-cycle in the
heptagon adjacency graph, forbidden. Thus H3 is absent.

At a marked corner of a B2 both incident boundary edges
are mixed and, with P1 absent, necessarily meet B4.
The two distinct B4 are themselves adjacent by the three
facial sectors at that corner. With their central B2
they form a heptagon triangle, forbidden. Thus B2 is absent.

The only remaining types that have any marks are H4,
B3, and B4. None can meet any of P0,H0,B0 in the pair
table. Consequently the vertex set of the dual indexed
by marked faces has no adjacency to any unmarked face.
It is nonempty if there is a marked vertex, because every
core vertex lies on its three incident faces. It is proper
because the projective-plane Euler equation gives (6+R)
pentagons, where R is the number of heptagons, and they are
all P0. The dual is connected, a contradiction. If there
is no marked vertex the prior unmarked theorem applies.

## Class 2: arbitrary marks with isolated pentagons

As above P4 is impossible. If a pentagon is P5, all five
of its edges meet B4. Those five distinct neighbors are
cyclically adjacent by the core vertex rule, forming a
simple heptagon 5-cycle. Thus P5 is also impossible.

Suppose a P1 occurs. At its marked corner both its
incident boundary edges have one marked endpoint. Each
of their two adjacent faces must be P1, H3, or B2.
If neither is P1, the two types lie in {H3,B2}, but
H3–H3, H3–B2, and B2–B2 have no allowable edge at all in
the pair table. These faces must meet across the third
core edge at the marked corner, a contradiction. Hence
a P1 needs an adjacent P1, forbidden by pentagon
independence. Now no pentagonal face contains a mark, and
Class 1 applies.

## Further local consequence and scope

The connected marked-face argument is local to each
component of the induced dual graph of marked faces.
Under no heptagon triangle or 6-cycle, **each nonempty
marked-face component** in an avoidance candidate must
contain a marked pentagon. Otherwise its mixed-contact
neighbors are themselves marked and inside the component,
so the two preceding eliminations apply internally; the
component then has no edge to any unmarked face either.
The whole dual cannot be this component since pentagons
exist and this component has no marked pentagons.

The checker uses only integers and finite words.
Geometric arguments are written proofs, not Lean-verified.
