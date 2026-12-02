# Every arm of a nonadjacent terminal has a dyadic path

Let D be the powers of two at least four and N the order of a
smallest Erdős–Gyárfás counterexample. Let H be a connected, finite
simple graph with distinct, nonadjacent degree-two terminals a,t;
all other vertices have degree at least three. Write h=|H| and
assume 2h≤N, H has no D-cycle, and S+2 avoids D, where S is the
set of lengths of simple a–t paths. These hypotheses hold for either
balanced cut side with nonadjacent terminals, without bounding |S|.
The latter interpretation uses [Ducoffe–Dumitru, Theorem 2.3](https://arxiv.org/html/2609.28594v1),
closing each old terminal path through the original cut vertex.

**For every u adjacent to a, there is an actual simple a–t path
through the first edge a–u of length in D.** The same holds at t.
In particular both H−a and H−t are nonbipartite.

To prove the arm statement, delete a and add edge ut. This edge
was absent because a–u–t would give length 2 in S, contradicting
the forbidden shift by 2. The vertices u and t now have degree
at least three. The only possible degree-two defect is the other
neighbor of a. If there is no defect, use the new graph directly.
Otherwise identify that sole defective vertex across two disjoint
copies. The result is simple, has minimum degree three everywhere,
and has order 2h−3<N. Every simple cycle in the doubled graph
lies within one copy, since two copies share only one vertex.
Thus H−a+ut contains a D-cycle. It must use the new edge ut, as
H−a has none. Open it at the new edge and prepend a–u; this is
an actual simple terminal path, of the same length, through u.
No connectivity assumption on the intermediate graph is needed.

For the bipartiteness claim, if H−a were bipartite the two arm
witnesses would give odd paths to t from both neighbors of a
(drop the first edge, from an even dyadic length). They would
therefore have the same color, opposite t, and adding a would
preserve bipartiteness. But the two-copy comparison made by
identifying one terminal and joining the other by an edge has
order 2h−1<N and minimum degree three. Its only new cycle
lengths are in S+S+1. A power-of-two hit there forces S to
contain both parities, impossible in bipartite H. The argument
for H−t is symmetric.

This strengthens the individual-length statement in
[iis:2611.00577](https://isitsolved.com/journal/2611.00577/a-lean-formalization-of-iis-2611-00573-and-individual)
to each prescribed incident terminal edge under these hypotheses.
It does not require the two arm powers to coincide or their
paths to be disjoint. The short repair above supersedes the
special all-four-cubic comparator for arm diversity; that
companion's separate cross-offset statements are unaffected.

## Both-terminal deletion

If Q=H−{a,t} is bipartite, then each portal's pair of neighbors
lies in the same connected component of Q and has opposite
colors there. Indeed H−a is obtained from Q by adding t with
two incident edges; to be nonbipartite it must have a cycle
through t whose Q path is odd. Repeat with H−t. In fact Q is
then connected, since each portal attaches only within one
component of Q, the portals are nonadjacent, and H is connected.

The conditional two-portal comparator in the [companion proof](PROOF_HIGH_FAST.md)
therefore applies in this bipartite-remainder case without the
extra assumption that the four neighbors were cubic in H.
The neighbors are pairwise distinct because S+2 misses D, and
each loses exactly one incident edge in Q. All have degree at
least two there, and the connector with sole defect q still
restores every one to degree at least three. Consequently, either
H has vertex-disjoint odd cycles through its two terminals
respectively, or **each monochromatic cross pair** has a Q-path
whose length plus two lies in D. Any two vertex-disjoint such
cross paths with the same associated dyadic value P would
close in H to a simple cycle of length 2P via the two old
terminals. This last case is forbidden, but distinct target
powers or intersecting witnesses are not excluded.

These are structural statements, not a solution of the full
conjecture or a Lean claim. The independent finite check in
arm_controls.py verifies the cycle/path bijection, defect
accounting and doubling on small literal graphs; the proof
does not need any finite graph assumption.
