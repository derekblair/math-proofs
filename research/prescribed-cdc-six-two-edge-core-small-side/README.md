# Two-edge common core, one- or two-support middle twig

For a robust six-mark no-flow tree, consider a common intersection I
of its six label Steiner subtrees consisting of a path with two edges.
Assume the two exterior arms at each leaf have disjoint supports of
sizes at most four, so each exterior partition has type (2,4) or (3,3).
Assume the exterior twig at the middle vertex has support size one or
two. We exclude this restricted configuration. This is not a general
statement about two-edge cores, overlapping exterior arms, or longer
common intersections.

In a no-flow object no rooted arm can have a pure pair translation
period: merge that pair and apply the established robust relative
five-mark theorem to obtain a flow whose split can be restored.
In particular a two-support middle twig has one of the three
nonfull local scalar profiles, with minimum singleton cut at most one.
The same unordered exterior partition at both leaves is already
impossible: place all three path vertices on one side of that terminal
cut and cut one exterior stem at each leaf. If the middle twig is
monochromatic, or both its marks lie on one side, at most one
additional stem cut separates it as needed. If its two marks straddle
the partition, choose the path's side realizing its cheaper oriented
local cut, at most one, again giving a total cut at most three.

Fix the left partition up to simultaneous label relabeling and
choose a representative of the right partition together with the
middle twig support under its stabilizer. Endpoint exchange and
swapping exterior arms are allowed, without changing any of the
normalized profile sets. For unlike endpoint types fix (2,4) first.
The enumeration visits all 720 permutations before canonicalizing
the joint right partition and middle support. This gives 14 orbits
for a one-support middle twig and 28 for support two.

Compile each endpoint's exact physical six-load profile from the
labelled two/three/four rooted catalogue; the last coordinate is
always forced by the fixed stem. Then, at the middle vertex, rotate
the left profile from normalized stem 1 to physical stem 2 and the
middle twig to stem 3. Add them with XOR at all overlapping labels
and take also the global palette swap of colors 2 and 3. This is
the exact profile for the side consisting of the left endpoint
and middle twig together, normalized on the right edge. Compute
paired clipped cuts by the usual min-plus graft formula. The
independent literal Python replay expands all six coordinates from
the base profiles and separately computes every paired cut for
both twig sizes (870 and 6,525 checked fixtures).

Group the two edge sides by their singleton cut envelopes and skip
only pairs of groups incompatible with a necessary robustness
test. With support one there are 5,592,809,675 implicit pairs and
54,124,787 singleton-eligible pairs. With support two there are
31,398,458,271 implicit pairs and 950,166,889 singleton-eligible
pairs. Every eligible pair has an intersecting exact physical
color profile. No other cut test is needed.

Run the source-only replay from adjacent exact four-mark source
certificate shards, or pass their joined exact file. This is an
exact finite C++ proof stage with independent Python controls, not
an end-to-end Lean theorem.
