# Sharp (C_8)-free strong-clique bound at degree at least 18

For a finite simple (C_8)-free graph (G) with maximum degree at
most an integer (Deltage18), its strong clique number is at most
(7Delta-21). Hairy (K_7) attains the bound. At (Deltage19),
every equality **edge set** is a hairy (K_7); this does not classify
all (G)-edges outside that set.

This is a partial-range paper proof with an exact C++17 census,
not an end-to-end Lean proof or a priority claim. The
[original conjecture](https://arxiv.org/abs/1903.06087) and
[Cho–Choi–Kim–Park](https://arxiv.org/abs/2003.10139) give the
published context. The matching input used here is their Lemma 4.3
for (k=4), as derived in the
[pinned corrected paper proof](https://github.com/derekblair/math-proofs/blob/722b7898d4e812a1d4fffd4cb067db024b0390fd/research/dossiers/strong-clique-cckp-lemma43-corrected/proof/CORRECTED_PROOF_v2.md).
The repaired lemma is a paper input; at the pinned snapshot the
[Lean report](https://github.com/derekblair/math-proofs/blob/722b7898d4e812a1d4fffd4cb067db024b0390fd/research/dossiers/strong-clique-cckp-lemma43-corrected/lean-wip/BUILD_REPORT.md)
had checked Defs and Special, not PathLemma or the main theorem.
No conclusion about the version-of-record proof is used.

## Matching reduction

Let (H) have exactly the given strong clique edge set, so two
disjoint (H)-edges always have a bridge in (G). Do not assume
(H) is induced. Lemma 4.3 gives (
u(H)le7). For a
Tutte–Berge witness (U), put (d=7-|U|); the component counts
(t_C=lfloor|C|/2floor) on (H-U) sum to at most (d).
Since (t(2t+1)) is superadditive,
[
 |E(H)|le(7-d)Delta+d(2d+1).
]
For (2le dle7), the needed threshold (2d+1+21/d)
is convex on this interval, with endpoints (15.5) and (18).
Thus the inequality suffices for (Deltage18), and is strict
if (Deltage19).

For later use put (I=V(H)setminus U), (N_x=N_H(x)cap I)
and (S_x=N_G(x)cap I). If (xy) is absent in (G[U]), then
(N_xsetminus S_y) and (N_ysetminus S_x) are disjoint and
completely joined in (G): for such (a,b) the only possible
bridge of (xa,yb) is (ab). Having at least three in both
would give the simple cycle (x a_1 b_1 y b_2 a_2 b_3 a_3 x).
Thus at least one exclusive set has size at most two. This
argument also applies if (H[I]) has edges.

## Six-vertex witness

Here (d=1) and at most three edges lie inside (H-U).
For a violation (|E(H)|ge7Delta-20), the exact incident-edge
count gives
[
 sum_{xin U}(Delta-deg_H(x))+|E(H[U])|le23-Deltale5.
]
Each edge of (G[U]setminus H[U]) uses two units of the slack,
so (|E(G[U])|le5). With (t_x=Delta-|N_x|), the sum of
the six (t_x) is at most 10. Remove a vertex so that the
remaining sum is at most 8: if it is initially 9 or 10, remove
one of maximum (t_x). On the other five vertices the complement
of (G[U]) has a component of order at least four. Otherwise
a partition into components of order at most three would force
at least six cross-edges in (G[U]).

Take a tree (T) on four vertices in this complement and root
it. For a directed tree edge (x	o y) the exclusive-set
bound implies (|N_xsetminus N_y|le2+t_y).
Indeed if the small set is (N_xsetminus S_y), use
(|S_ysetminus N_y|le t_y). Otherwise
(|S_xcap N_y|ge |N_y|-2) and (|S_x|leDelta).
A member of (N_{m root}) missing somewhere in (T) exits
the (N) sets along a tree edge. The union bound yields
[
 igl|igcap_{xin V(T)}N_xigr|ge
 Delta-sum_{xin V(T)}t_x-6ge4.
]
The resulting (K_{4,4}) contains a (C_8).
For an equality case at (Deltage19), replace the first
budget by (24-Deltale5); the same argument excludes (d=1).

## Seven-vertex cover

Now (H[I]) is independent. Let (F=overline{G[U]}),
(m=|E(F)|), (a_x=deg_F(x)), (g_x=6-a_x), and
(e_x=Delta-g_x-|N_x|ge0).
Counting (H)-edges gives
[
 |E(H)|=7Delta-21+m-sum_x e_x
             -|E(G[U])setminus E(H[U])|.
]
A violation has (mge1), (sum_x e_xle m-1).
For (xyin E(F)), the exclusive bound above gives
[
 |S_xcap S_y|ge Delta-2-max(g_x+e_x,g_y+e_y).
]
A simple cyclic order of length (r=4,6,7) on (U) with
exactly (8-r) edges of (F) gives a (C_8) if those
missing edges can be filled with distinct common neighbors in
(I). The exact mask census below guarantees such a pattern
in every nonempty (F). It remains to choose the distinct
neighbors.

At (Delta=18) take heavy to mean (e_xge8).
Every light endpoint of a missing edge has (g_x+e_xle12),
so a light-light missing edge has at least four choices.
For (mle16) there is at most one heavy vertex (h).
Its incident missing edges have at least (11+a_h-m) choices.
If this is at least two, assign those missing edges first
(there are at most two on a cycle), then assign light-light
edges. If not, (F-h) has at least ten edges on six vertices
and contains a (C_4); its four light-light edges suffice.

When (m=17), the case of at most one heavy vertex gives a
light (C_4) by deleting it if present: at least eleven edges
remain on six vertices. If there are two heavy vertices, their
slack is exactly eight each and their complement degrees are
at least two ((m-15)); all missing edges have at least four
choices. When (mge18), at most two vertices are heavy.
Delete those and arbitrary others up to two deletions; at most
eleven edges are lost, leaving at least seven on five vertices,
hence a light (C_4). The (C_4) tests follow because in a
(C_4)-free (n)-vertex graph the number of unordered pairs of
neighbors summed over centers is at most (inom n2):
convexity excludes nine edges on six vertices or seven on five.
This proves the bound at 18 and above.

At equality for (Deltage19), a nonempty (F) would have
(sum e_xle m). Reduce one positive (e_x) by one if
necessary to get a vector (e') of sum at most (m-1).
The actual common-neighbor lower bounds at (Deltage19)
are at least the bounds computed with (e') at 18. The
same finite pattern and assignment proof forbids nonempty (F).
With (F) empty, equality in the edge identity gives (e=0)
and every edge of (G[U]=K_7) in (H). Two different vertices
of (U) cannot share a neighbor in (I), since a Hamiltonian
path of (K_7) between them plus that neighbor is a (C_8).
Each therefore has its own (Delta-6) leaf edges in (H).
Conversely this hairy (K_7) has (7Delta-21) edges, all
pairwise strongly adjacent, and no cycle of length 8.

## Exact pattern replay and remaining scope

Run:

```text
c++ -std=c++17 -O3 mask_census.cpp -o mask_census
./mask_census
```

Each of the 21 pairs on seven vertices is one bit. Every simple
cyclic order is enumerated once up to rotation/reversal. The
cycle-mask banks have 105, 420, 360 entries at lengths 4, 6, 7.
All 2,097,151 nonempty 21-bit masks are checked. With priority
4, 7, 6, the counts are 1,933,712, 162,907, 532. The last
category splits by (m=6,7,8,9) as (7,105,315,105).
The program requires integer bit operations only. The threshold
below 18 and equality uniqueness at 18 are not claimed here.
