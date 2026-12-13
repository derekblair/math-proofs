# Explicit finite cutoff for each fixed cubic-vertex surplus

The [centered quotient and defect counts](../GIRTH-AND-QUOTIENT.md)
and [ordered good-graph bound](DEFECT-CUTWIDTH.md) imply a finite
search reduction at each fixed surplus d=ℓ−2h. This does not provide
a uniform bound as d varies, and the explicit cutoff is far too
large for finite exhaustive searches. No Lean or priority claim.

Work in the following **structurally constrained class**, not in a
putative sequence of globally smallest counterexamples. A finite,
simple minimum-degree-three graph has independent high vertices H;
each low vertex has degree three and at most two high neighbors.
Its doubled L2 projection M is simple and 2-degenerate. Each
isolated L2 pair has a unique degree-four common high center, and
the centers for different pairs are distinct. The centered-triangle
quotient is simple as in the preceding proof. Every globally
order/size-minimal Erdős–Gyárfás counterexample meets these premises
by the cited deletion and projection results. The class also makes
sense independently of whether any counterexample exists.

Write P for the number of contracted triangles, r=ℓ−2P for
surviving lows, E for total high-degree excess above four,
and δ=2h−|E(M)|. The census gives
  d=E+δ+ℓ₀,  r≤3E+6δ+4ℓ₀.
All terms are nonnegative. Quotient good edges correspond to
the two outside slot incidences from a contracted triangle;
they induce a subgraph B of M on the high labels. Defects are
either high-to-surviving-low or internal to surviving lows.
Their high incidence count is c=2r−2d+E≤10d.

**Theorem.** For an integer d≥1 set W=10d and H₀=floor(35d/2). Define
F(2)=2 and F(w)=512 F(w−1)^2 for w>2, equivalently
F(w)=2^(10·2^(w−2)−9).
Then every graph in the stated class satisfying

  n > d + 3[H₀+(H₀+1)(F(W)−1)]

has a simple dyadic cycle of length at most F(W). For d=0
there is no nonempty graph meeting the structural premises.
In particular for fixed d these premises make the residual
counterexample search finite. In particular any unrestricted minimum
counterexample of order n has d ≥ (log₂ log₂ n)/10−O(1), hence
ℓ ≥ 2n/3+(log₂ log₂ n)/30−O(1). This is a growing additive
strengthening, not the Erdős–Gyárfás conjecture resolved for any
unbounded range of d.

## Reduction to finite port words

Take a 2-degeneracy order of B, using just the h high labels.
The good edge cut in every prefix is at most c: its increment
at a high is 2 forward-good-degree minus total-good-degree,
hence at most 4−deg_B(v)≤deg_defect(v). Their total is c.
Call a label regular if it is a tile, has good degree four,
and has forward good degree two. Then it has two edges in
each direction and no defects; the regular vertices occur in
at most one more run than there are exceptional labels.

The sum of forward-degree deficiencies from two is
2h−2P=r−d, so at most r−d labels fail forward degree two.
At most c+E labels can fail good degree four: a failure
touches a defect or occurs at an original excess-degree high.
There are (r−d)/2 non-tiles. Their union has cardinality at most
  3(r−d)/2+c+E ≤ 9E+(35/2)δ+(21/2)ℓ₀ ≤ H₀
(the last inequality uses integrality).
Thus if h>H₀+(H₀+1)(F(W)−1), some regular run has at least F(W)
events. If d=0, these same bounds give no exceptional labels
and cut width zero, so nonempty runs with two good edges forward
are impossible; hence h=ℓ=0.

On a regular run there are w≤W wires: assign a label to each
good crossing edge just before the run. At each event (one
regular tile), biject its two incoming wires to its two outgoing
edges, retaining the wire names. The pair of participating
labels is unchanged by the event. Record also which of the
four half-edges meets the center (twice) and which meets its
two different slots. Thus there are at most 12 binom(w,2)
symbols. An internal edge is determined by two consecutive
occurrences of one wire label. It meets a slot at exactly one
end, and there are no parallel edges. Edges running outside a
finite word are left unrepresented. A contiguous subword
inherits exactly the internal edges between its positions,
so simplicity, port compatibility and all cycle lifts are
inherited.

## Finite wire lemma with explicit quadratic recurrence

A conforming word on at most w nominal wires of length at least
F(w) forces a dyadic cycle of length at most F(w) in its expanded
triangles using only internal wire edges. For w<2 no event is
possible. For w=2, two consecutive meetings of the only possible
wire pair would give parallel edges, so no conforming length-two
word exists.

For w>2 put L=2F(w−1)≥4 and take a word on 128L² positions.
If any L-window has a disconnected wire interaction graph on its
w nominal labels (including unused labels), divide the labels
into two nonempty unions of components. One part accounts for
at least L/2 events in the window. Retain just those events.
Deleting events on other labels does not change any internal
edge on retained labels, since its endpoints must be consecutive
occurrences of its own label. This yields a conforming word on
at most w−1 labels of length at least F(w−1), and induction forces
a dyadic cycle with the desired length bound. Therefore it suffices
to consider the case in which every L-window has a connected
interaction graph on all w labels. Each wire then occurs in
every L-window. Edges along any wire span at most L positions.

The w wire paths run from their first occurrences in the first L
positions to their final occurrences in the last L positions.
A vertex meets at most two of these paths, so no single vertex
separates the left and right endpoint sets. By directed vertex
Menger, there are two vertex-disjoint chronological paths crossing
the entire word. Call them rails. Each rail visits every L-window
lying strictly between the two endpoint sets, because all its
edges span at most L positions.

In any such window select one vertex of each rail. The two events
are connected inside the window: join a wire of the first event
to a wire of the second in the window's interaction graph, choose
a meeting event in the window for each consecutive wire pair,
and follow these wires between meetings. All connecting paths
along a wire remain inside the window. Simplify to a path and
trim to the portion from its last first-rail vertex before its
first second-rail vertex. The result is a connector with no
interior vertices on either rail.

Index positions starting at zero. For each j from zero to 60L
use the L-window starting at L+2Lj. These windows lie strictly
between the endpoint sets: the last ends at (120L+2)L−1, before
128L²−L. Fix the connector of window zero. For each j≥1 combine
the connector in window j with the two intervening rail segments
and the fixed connector. This is a simple quotient cycle. Let
s_j be the *sum of the two rail-segment lengths*, k_j the cycle
length, and q_j the number of active tiles, i.e. traversals using
distinct ports. Every edge is good and has exactly one slot end;
each active tile accounts for at most two slots, so q_j≥k_j/2.
The lift interval contains every integer in [k_j+q_j,k_j+2q_j].

The rail-segment sum s_j increases strictly, and each step adds
at most 2(3L−1)<6L edges. At j=60L each rail's span from its
first connector is at least 120L²−L+1; since an edge spans at
most L, s_(60L)≥240L. Let j₀ be the first index with s_j≥48L.
Because s_1<6L and the increments are <6L, we have s_(j₀)<54L
and k_(j₀)<56L (add the two connectors). From that index on,
q_j≥s_j/2≥24L. Moving to the next window changes fewer than
8L edges of the cycle, counting the two rail extensions and
both right connectors. The set of active tiles can change
only at endpoints of changed edges, so the starting lengths
k_j+q_j differ by at most 24L. The resulting intervals overlap.

The next dyadic length at or above the first starting length
is less than 224L, since that start is at most 2k_(j₀)<112L.
The last right endpoint is at least s_(60L)≥240L. A dyadic lies
in their union and lifts simply. Its length is ≤128L², since
L≥4. As F(w)=128L², this completes the induction.

This is a finite local argument using port geometry and overlapping
lift intervals, not a finite-state recognition claim about arbitrary
power-of-two lengths. The replay script exhausts small widths and
is a control, not the source of the unbounded proof.
