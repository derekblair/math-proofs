# Sparse exact low-coordinate matching and connected profiles

Use the color basis A=(0,1), B=(1,0), C=(1,1) at the trivalent
vertices of a leaf-marked tree. "Selected" means A or C, so every
internal vertex has exactly two selected tree edges and exactly one
omitted (B) edge. A single-coordinate constraint specifies the
parity of the selected leaves of each mark, not the full color sum.

## A direct subcubic matching reduction

Keep the original internal vertices and each original leaf as a
different port. In the rooted problem with stem normalized to A,
omit the virtual parent leaf and the stem edge from the matching
graph, but regard the stem as selected in the coloring. Outside the
mark gadgets, an edge in the matching is an original omitted edge.
Thus each original internal vertex has exactly one omitted incident
tree edge. The selected complement in the uncontracted tree is a
disjoint set of paths; A/C can be alternated on each path, with the
given stem A on the one containing the root stem.

At each mark connect its real ports in a single even-completion
gadget; add one dummy port iff desired selected parity is odd. If
there are q ports after the dummy choice, they can be joined by a
clique. The residual ports, those not covered by original tree
edges, have a matching precisely when their number is even. This
includes a dummy if present, so checks the desired parity of the
real selected leaves.

Here is a smaller sparse replacement. For q=0 or 1 no edges are
needed; for q=2 use just the port-pair edge. For q≥3 take a
trivalent tree with q leaves and replace every internal vertex by
a triangle, giving each incident half-edge its own triangle
vertex. Identify each leaf-side triangle vertex with its port,
and connect different triangles along the retained internal
tree edges. There are q−2 triangles and 2q−6 new relay vertices.
Choosing an external original edge consumes its port; choosing
a bridge consumes both half-edge representatives. A triangle
can finish its internal matching iff its consumed count is odd,
with a unique internal matching for a given valid condition.
Induct from the ends of the bridge tree, choosing the single
required incident bridge bit at each eliminated triangle.
The final condition is global consistency of these equations:
total consumed external ports must have parity q−2 mod 2,
equivalently an even number of ports must remain. This proves
the gadget for every set of occupied ports, not only an aggregate
count, without assuming the external edges can be rearranged.

The resulting matching graph is linear-size and subcubic.
The classical [Micali–Vazirani matching algorithm](https://doi.org/10.1109/SFCS.1980.12)
therefore tests a single given parity vector in O(N^(3/2)) time
when the number of marks is unbounded. For fixed few marks,
the usual small-state tree DP can be faster. This is one
coordinate only, not a full nowhere-zero flow algorithm.

## Exact connected parity DP

A selected subset of the physical tree decomposes into A/C
paths. Their mark endpoint multigraph Q has one edge per
completed path, allowing loops and parallel edges. A rooted
profile needs only (i) a bit recording whether the stem is
selected, (ii) the selected mark-parity vector, (iii) the mark
at the open path endpoint when the stem is selected, and (iv)
the partition of marks induced by completed path connectivity
(with marks not used yet in singleton blocks).

For a fork with selected stem, exactly one child stem is
selected; retain that open mark, xor the parity vectors,
and take the union of the two equivalence relations. For an
unselected stem both child stems are selected; close the path
joining their two open marks, add that extra connection to
the union, and xor the parities. The leaf seed is a singleton
open marker with its corresponding parity bit if its stem is
selected, or an empty profile configuration otherwise. To
join two halves on a common original edge, require equal
stem selection and close their open pair just when selected.
These operations are equivalent to actual physical edge
selection of internal degree two, by induction.

For fixed parity and open endpoint, a coarser achievable
partition dominates a finer one: every subsequent union,
path closure and endpoint test preserves the partition order.
Keep only maximal achievable partitions per state. This
does not lose any witnessing connected configuration and
does not introduce any unattainable one. The resulting
algorithm determines existence of a parity-zero choice with
connected Q exactly on every tree input; it does not prove
that one exists in all robust inputs.

If all selected parities are zero, choose any alternating
A/C coloring of each path and put B on all omitted edges.
Flipping a path toggles the other coordinate at its two
marks. Over F2 the endpoint incidence vectors generate
precisely the vectors with even coordinate sum in each
component of Q: pair the odd vertices in a component and
take the xor of edge-paths joining each pair. A loop gives
the zero toggle. The initial component defect is the parity
of its B leaves plus its even-length A/C paths, independent
of the orientations. Thus one fixed edge selection admits a
full balanced coloring iff all component defects vanish.
In particular connected Q suffices, since the global sum
of both coordinates at leaves is zero by summing the local
internal conservation constraints. Connectedness is stronger
than necessary.

The disconnected-Q condition has an exact alternative
description. Some nontrivial mark-respecting partition of the
tree has all its cut edges omitted. In one direction assign
each selected path to the side containing its endpoint marks;
it cannot have terminals on different sides. In the other,
no selected path can cross a cut that uses only omitted edges.
This does not guarantee a single matching can avoid every
such cut, even if each one can be avoided individually.

## Checks and exact scope

- verify.py checks clique and sparse-gadget matchability by
  independent finite matching search against raw literal
  ternary profiles: 900 trees and 18,900 parity targets.
- connected_dp.py compares full and dominated profiles to
  literal enumeration of every selected edge subset on 378
  small trees. This is semantic validation, not a proof of
  a universal connected zero-parity configuration.
- forced_control.py is a separate independent control for the
  sibling global one-coordinate forcing theorem. It tests
  3,753 lower-order selected-edge requirements, including
  1,383 impossible stars; 4,620 four-matching requirements;
  and an explicitly planted four-edge terminal cut with
  the correct even success, odd failure and all three-edge
  successes. It does not itself prove that theorem.

Run bash replay.sh (Python standard library only). No claim of
novelty for perfect matching, partition dominance, or ordinary
incidence-space facts separately, and no general six-mark
two-coordinate completion claim.
