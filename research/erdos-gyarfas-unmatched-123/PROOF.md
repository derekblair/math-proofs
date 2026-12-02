# The order-121 unmatched disconnected exterior window

This is conditional on the existing articulation analysis, not a proof of the
Erdős–Gyárfás conjecture.  In the chordless four-distinct unmatched case, the
two exterior components are two-poles X and Y, their portals are distance at
least three, and the whole graph has order 2(|X|+|Y|)+13.  Let D be the
powers of two starting at 4.  Use the [exact two-pole order floor 25](../erdos-gyarfas-two-pole-order24/PROOF.md) and the [prior forced-route exclusion](../erdos-gyarfas-unmatched-119/PROOF.md) of simultaneous component orders at most 28.  Therefore the
only way for the whole graph to have order at most 121 is {25,29}.

The [prior smaller-graph closures](../erdos-gyarfas-coupled-closures/PROOF.md) require that each pole's terminal-length set hits
D after shifts 0,1,2,4, and the pair sum hits D after each of 0,1,2,3,4,5,7.
The old scaffold forbids single shifts 3,5,6,8 and double shifts 6,8,9.
These refer to actual vertex-simple paths; the original closure proofs construct
the smaller graphs and use separate poles for the two path summands.  More
precisely, the old unmatched one-excursion actual cycle offsets are 5,6,8;
the separate +3 prohibition lifts via old terminal path of length P+4∈D+1.
The old two-excursion actual cycle offsets are 6,8,9.  For the inherited
unmatched +4, +5, +7 repair graphs, the offset table (standalone cycle
lengths; X-only; Y-only; both) is respectively
(∅;3;3;4), (3;5,6;5,6;5,6), (3;3;5,6;6,7).
Direct identifications/links yield +0,+1,+2,+3. The componentwise shifts
0,1,2 come from single-pole portal identification, edge, length-two path;
the triangle repair gives +3 or +4 and +3 is already forbidden.

## 29-pole has no terminal path of length 28

Now both terminal spectra are bounded by 27 even though one pole has 29
vertices.  The earlier shift-7 deduction only requires this spectral bound:
the +4 cap must use an 8- or 16-power because lengths are ≥3 and length+4≤31.
The poles cannot share that exponent by old double offset 8, since
two paths D−4 then close to the power 2D.  Write A for the 8-cap,
B for the 16-cap; thus A has length 4 and B has 12.  For a pole's
+2 closure, D=4 would use the inadmissible length 2; D≥32 is too long.
The other pole's +4 cap rules out using the same power via double offset 6,
so A has length 6 and B has 14.  By the +0 closure B has a dyadic length
≤27, but cannot have 4 (using A4 and old double +8) or 8 (old single
+8); hence B has 16.  A's +1 closure cannot use length 3 (old single +5)
or length 7 (using B16 and old double +9), and cannot use length 31.
It therefore has length 15.

For each pole keep lengths 3…27 avoiding the four old single offsets
and all three old double offsets together with its partner's three now
established lengths. One obtains exactly the safe supersets
A={4,6,15,16,17,18,19,20,21,22,23,25} and
B={7,12,14,15,16,21,23,25}. The joint +7 closure cannot hit 16
because the smallest sum plus 7 is 18; it cannot hit 64 because the
largest is 57. To hit 32 it must use sum 25, whose only two pairs in
these supersets are (4,21) and (18,7). In particular **every step
in this reduction uses only spectra bounded by 27**, not a bound on
the actual number of vertices in either component. No new cap power
below or above 8/16 becomes possible.

Keep these roles throughout: if the path owner had order 25 in the first alternative,
it is already excluded by the B21-through-28 replay; likewise the A18
alternative at order 25 is excluded by the A18-through-28 replay.  Thus the
new tests are at order 29 with an actual forced length-21 route and partner
witnesses (4,6,15), or an actual forced length-18 route and partner witnesses
(7,12,14,16), respectively.

Fix the actual route as vertices 0…L, generating the induced outside graph
up to isomorphism. It is C4- and C8-free. The sparse generator is hereditary:
on adding the next vertex, reject a pair of proposed neighbors joined by a
simple length-2 or length-6 path in the old graph, exactly preventing newly
created C4 or C8. Canonicalization starts from the degree/neighbor-color
refinement and exhausts each invariant color cell modulo literal twins.
Swapping two vertices with identical other-neighborhoods is a graph
automorphism, so their relative order can be fixed without missing a
canonical form. The alternate component-factor generator labels connected
pieces and sorts the multiset of canonical forms instead, equally exact.

For each possible attachment pair on an outsider, its difference d along
the route must avoid d+2 in D, and the shortcut yields a real path of length
L+2-d. Enumerate all attachment sets satisfying these pair constraints and
giving the outsider degree ≥3, with the portal remaining degree caps. As
each attachment is added, discard an actual C4/C8/C16 or a forbidden actual
portal path. An original graph's exact outside attachments are among these
possibilities; all rejection predicates are monotone. After a complete
attachment seed, optionally finish with the exact chord procedure below.
The tests deliberately allow any additional terminal path compatible with
the stated actual witnesses, not just those witnesses. The absence of 28
is imposed directly by the allowed-profile mask.

## 29-pole has a terminal path of length 28

That path spans the 29-pole. Enumerate all subsets X of the 15 single-shift
compatible terminal lengths of the 25-pole. Let Y be all lengths of the
29-pole compatible with X's old double shifts. Test both individual and
joint closure requirements, then saturate X by including every length
compatible with Y. This covers every actual spectrum pair: fixing its X
first gives a Y superset of its actual Y, so no existential requirement
is lost; the added X lengths remain compatible. Saturating cannot introduce
an invalid old cycle shift. The ten surviving maximal worlds have three
inclusion-maximal Y profiles, all allowing 28.

Fix any actual Hamilton portal route as the path 0…28. An extra edge ij with
d=j-i creates a cycle of length d+1 and a terminal shortcut of length 29-d.
Keep only chords passing those necessary conditions. To add a chord ij,
detect a new C4/C8/C16 by checking exact simple paths of lengths 3/7/15
between i,j in the old graph. Also reject a real forbidden portal path.
Then choose the degree-deficient vertex with the fewest allowable incident
chords and branch on every such chord. An extension to any real qualifying
graph must contain one of those chords, and recursion strictly adds edges.
Once no degree deficit remains, stop with the degree-feasible subgraph.
Deleting unused chords is safe because the search only enforces prohibitions;
not adding real positive witness paths is a relaxation. All three profiles
close at 11, 19, 38 states with no surviving graph.

### Result and independent finite controls

The length-21 no-Hamilton branch has seven outsiders: 117 canonical
outside graphs, 28,480 attachment states and no complete seed. The
length-18 branch has ten outsiders: 3,990 canonical graphs, 96,199
attachment states and no complete seed. An independent individualization-
refinement labelling schedule generates exactly the same 3,990 outsider
isomorphism classes and independently gives zero complete attachments
(121,667 states in its different label and attachment order). It similarly
checks the 117 order-seven classes (29,595 states, zero complete).
`verify_offsets.py` separately checks the old scaffold and repair tables,
as well as the two exact pairs in the inherited spectral disjunction.

All three cases are excluded. Thus the original minimum counterexample,
if it has this specified unmatched disconnected exterior, has order
**at least 123**. There is no claim for the other pairings, arbitrary
articulation, or the full conjecture. This is a computational finite
exclusion, not a Lean proof.
