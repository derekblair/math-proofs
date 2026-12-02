# Five terminal lengths for poles below the midpoint-doubling budget

Let (D=\{4,8,16,\dots\}) and let (N) be the order of a
smallest counterexample to Erdős–Gyárfás. A pole here is a connected
simple dyadic-free graph (H) of order (h), with two marked degree-two
portals (s,t) and all other degrees at least three. Let (S) be the
set of lengths of its actual simple terminal paths. Under the single
strict order condition **(2h+1<N)**, there are at least five distinct
lengths in (S). This is an all-order computer-assisted statement.
No literal containment in a counterexample or four-joint pairing
assumptions are needed.

## One extra closure only

The old generic half-size theorem already gives `|S|≥4`. Suppose
equality. The [structural](../erdos-gyarfas-exact-four-structure/PROOF.md),
[progression](../erdos-gyarfas-no-four-term-progression/AP_PROOF.md),
[short-route](../erdos-gyarfas-four-lengths-spine26/SHORT_PROOF.md), and
[distance](../erdos-gyarfas-exact-four-distance3/DIST_PROOF.md) certificates give (d(s,t)≥3); (S) is not an
arithmetic progression; its longest length (L≥26); (H) is
biconnected; (H-\{s,t\}) is connected; at most one off-longest-path
component has exactly two distinct contacts; and such a component
realizes the entire spectrum after replacing the chosen backbone
interval. Those results are reused, not reasserted from this replay.
They also give the smaller-graph obligations (S,S+1,2S+1) each
meeting (D), with (2S) denoting the two-fold Minkowski sum.

We need only one new obligation. In one copy of (H), add a new
vertex (z) on a two-edge (s)–(t) path. The terminals now have
degree three. The fresh midpoint is the sole degree-two vertex.
Take two disjoint copies of that augmented graph and identify the
midpoints, giving a simple minimum-degree-three graph of order
(2h+1<N). Its graph cycles are all within one of the two copies
(a simple cycle cannot pass twice through the articulation (z)).
Within an augmented copy, the cycles not already in (H) pass
through its new path and have exactly the lengths (S+2).
Consequently (S+2) meets (D). No triplication, pairing-specific
offset, or fourth-copy budget is needed for the result below.

## Complete finite domain

On a longest terminal path there are at most four distinct contacts
per outside component from the tree-rank/parity constraint. Chords and
a strict power-ear interval from every outside component are stabbed
by ≤2 spine gaps in the nonprogression case, and by one when the
three positive deficits are sum-free with repetition. The strict-ear
bounds in the sealed distance-three packet yield
(L+1≤3p[2(e+1)+4(e+2)]≤198), where (e≤2) is the count of
even positive deficits and (p≤3); its tighter one/two-gap local-cap
bound is also applied without change.

On lengths at least three, the sets (D,D-1,D-2) are pairwise
disjoint: the middle is odd, and the only two powers differing by
two would be two and four, with two not in (D). Therefore the
three required hits select three distinct entries of (S). Enumerate
each such ordered choice and the fourth entry up to 197, then sort and
deduplicate. Apply the nonprogression and (L≥26) filters, the
uniform length bound, and the (2S+1) parity/sum test. This gives
3,067 raw length profiles. The unchanged gap-local capacity screen
leaves 556 (498 one-gap and 58 two-gap), and the safe relaxed
gap-support screen leaves 402 (344 one-gap and 58 two-gap).

The support test for a contact uses only its own location and the
two selected power-ear endpoints of its outside component, so one
chord, pair, or three-point tree metric suffices to overestimate
the reachable contact coverage at a chosen gap. It does not force
these weak item choices to be simultaneous. In the one-gap class
the exact search retains all support gaps up to reflection, and in
the two-gap class it tries all pairs, weakening the support screen.

## Exact cover and audit

The exact search takes a representative weighted tree for each
outside component, preserving the selected power ear in a spanning
tree and one adjacent vertex for each distinct contact. Arms carry
the boundary edge; coincident inside attachment vertices are
allowed; zero quartet stems are contracted. Thus every simple
weighted path or cycle tested lifts literally within (H).
All edges of the old path are retained. All its vertices require
an extra incidence and both portals allow exactly one. Contact
groups of size two use all saturated alternatives for necessary
pairwise filters; their actual representative uses one power ear.
The previous proof that at most one such component occurs allows
the search to disallow a second. Two separate components cannot
give duplicate copies of the same representative item: they would
form a forbidden cycle of twice a common selected power length.

Compared with the previous solver, the fast catalog constructs
the same nonlocal ear shapes by translating each normalized
triple and quartet. A tree triple is determined by its three
integer pair distances with triangle inequalities and even
total. For quartets, the previous complete rank matrices followed
by the additive three-split test give all weighted shapes.
The new catalog removes tree items with a single-ear dyadic
cycle immediately (instead of deferring the same rejection to
weighted insertion), and under a one-gap cap discards any item
with no selected interval across any surviving gap.
Its exact agreement with the previous direct-catalog construction
is tested on 71 deterministic spectra, including large rare
profiles, with and without restricted gap sets. A partial positive
cover control is also provided.

The DFS branches on an as-yet uncovered spine vertex and tries
each allowable new item covering it. Every prefix of an actual
representative graph satisfies all weighted and pairwise tests,
so some branch would reach full coverage if an (H) existed.
The checks rule out any dyadic weighted cycle and any terminal
path with length outside (S); they do not require a compressed
graph to retain all of (S). The selected items uniquely determine
the remaining gap masks, validating memoization. In the one-gap
case, reflecting the whole graph permits restricting that gap to
the enumerated half. The additive two-gap cases are searched on
all gap pairs. The exact replay establishes that no one of the
402 length profiles has a covering representative (18573 search states).

## Consequences and limits

For the established disconnected four-joint exterior geometry,
the comparison order is (N=2(h_1+h_2)+13). Both components have
(2h_i+1<N), regardless of balance or the three possible pairings.
Thus each has at least five actual terminal path lengths. This
subsumes the smaller-component / comparable-unmatched-order scope
of the earlier multi-copy proof where the same two-pole hypotheses
hold. Also, in an articulated generic half-size pole (2h≤N), each
nonbridge tile of the established block chain is a proper smaller
pole of order (h_i<h), so (2h_i+1≤2h−1<N). There are at least
two such tiles; Minkowski addition yields at least (5+5−1=9)
terminal lengths (bridges only translate). This gives no exclusion
of all five-length poles, the last midpoint budget cases
(2h≤N≤2h+1) for biconnected generic poles, or full Erdős–Gyárfás.

The replay includes weaker arithmetic views under stronger
order budgets as cross-checks: adding the three-copy rings with
0,1,2 joins that are edges gives 41 domains when (3h−1<N);
adding 3 edge joins gives 21 when (3h<N). If (4h+1<N), the
doubled subdivided two-copy ring and the four-copy offsets 0…4
leave just three domains ((14,15,16,32),(14,15,16,33),(14,15,17,32)).
All are already covered by the larger 402-domain replay. See the
previous [ring construction](../erdos-gyarfas-ring-phase/PROOF.md)
for exact cycle lifts under these *optional* further comparisons.
