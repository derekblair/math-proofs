# Arbitrarily large bidirectionally entangled witness SCCs at k=4

The [64-vertex fixture](../clipped-strong.json) is not an accidental
bounded-size example. For every integer L >= 1 it gives a graph on
63+L vertices with the same original support overlap C4, a viable
disjoint tuple whose event graph is one SCC of size 45+L, and both
cross-port reachability directions in every native support clipped
to that SCC. This concerns a specified witness. It does not show
that all witnesses are difficult.

## Positive weight support-preserving substitution

Use the exact integer capped source distance d_i(v) of each label.
In its tight-arc digraph, contract its shortest-support vertices
to one node and topologically rank the quotient. As in the
[lexicographic port proof](../../pure-forest/ALL-FORESTS.md),
there is no quotient cycle: a tight excursion out of and back
into the support would itself lie on a shortest path. On the base
fixture with N vertices, let

    p_i(v) = (N+1)d_i(v) + rank(contracted support) - rank(image(v)).

With old weights multiplied by N+1, this is a feasible potential
with equality on exactly the edges in the old support D_i.
If a primary-tight arc is outside D_i, its endpoint quotient
ranks rise strictly. When primary slack is at least one, the
rank correction cannot close that gap. Every base fixture arc
belongs to exactly one D_i, which can be checked from the exact
weights and terminals.

Use site 1, a singleton event on interface (0,1) visited by label
1's designated path. It is not a clipping endpoint or an endpoint
of any of the eight certified native reachability connections.
Replace it by clones indexed 0 through L-1. The witness's native
owner (label 1) must traverse all clones in order on any visit:
incoming arcs attach to clone 0, outgoing arcs to clone L-1, and
consecutive clones are joined by arcs of length 2. Arcs owned by
the other label can enter or exit at any one clone; duplicate
them accordingly. Leave the rest of the arc incidences unchanged.

Let K=4L+1. For every old unsplit vertex use potential K p_i.
On clone a use K p_i(site 1) + 2a for label 1, and
K p_i(site 1) + a for every other label. For each reattached or
unchanged old arc set its length to the difference of its unique
old owner's new potentials.

The lengths remain strictly positive: before offsets the owner
increment is a positive multiple of K, and the offsets change
it by less than 2L. For every other label, the strict slack before
offsets is at least K and the two offset corrections change it
by at most 4(L-1), so strictness remains. The native clone arcs
are tight only for label 1. Every arc made tight for a label lies
on some native route to its terminal, by replacing the relevant
original route: use the entire clone chain for label 1, or choose
one clone for the other owner. Thus telescoping gives precisely
the desired shortest supports, not just a subset of shortest
paths. Paths for labels not owning the site are unaffected except
for the common weight scaling. The old support overlap graph is
unchanged.

## Event and clipping checks

In the actual native label 1 order the clone levels differ by one
in the decreasing direction of the interface potential; label 1
is base-reversed, so they increase in base order. Scaling ensures
that the levels of the new events lie between the old, different
neighboring levels of the original event. The event at site 1
was not tied with any other visited site on its interface. It
therefore expands to a directed chain of L events: precedence
from the old predecessor attaches at the first, and precedence
to the old successor leaves the last, both along the witness and
along the interface. Substituting a directed chain this way in a
strongly connected graph preserves strong connectivity. All
other event nodes remain unchanged. The designated paths remain
disjoint, since the other label’s designated path did not use
site 1. The two clipping endpoints of each label and the eight
connection endpoints are unsplit. Any required old connecting
path lifts to a legal new one, so both clipped directions survive.

The scripts below independently reconstruct exact shortest
supports and verify the supplied native witness, the full
event SCC size, and the clipped port reachability. Both scripts
use only Python's standard library. Example:

    python3 inflate.py ../clipped-strong.json 1000 > /tmp/expanded.json
    python3 verify_inflated.py /tmp/expanded.json --single

Exact controls at L=2,5,10,100,1000 give SCC sizes 47,50,55,145,1045.
Any original acyclic disjoint witness also lifts to an acyclic
one. Project refined events back to their original level-event:
every inter-event transition projects to the old ordering
(with transitive precedence allowed). A putative new directed
cycle must stay within one old event, where each distinct
refined transition increases its shared level. The original
fixture therefore still has favorable witnesses;
no necessity claim about choosing a bad witness, algorithmic
lower bound, or end-to-end Lean claim is made.
