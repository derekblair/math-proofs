# A rigid seven-edge matching in any C8-free strong clique

This provides a self-contained replacement for the matching
number input used in the [sharp bound](DEGREE7.md). It also
classifies the matching-seven equality case for every Δ≥7,
not just degree seven. The finite skeleton check is covered
by the two exact replays referenced below. This document
does not constitute end-to-end Lean verification of the edge
bound. The matching-number theorem itself is now checked in
[C8MatchingBound.lean](C8MatchingBound.lean).

Let H be a strong-clique edge set in a finite simple C8-free
ambient graph G. Suppose H has seven disjoint edges. On
their fourteen endpoints, retain these seven edges and
choose one ambient bridge for each of the 21 unordered
pairs. This is always possible by strong adjacency.
Each retained vertex has degree at most seven **regardless
of the degree of G**, since its matching pair contributes
only one bridge to each of the other six pairs.
Thus the exact [seven-pair skeleton census](DEGREE7.md)
applies without an ambient degree hypothesis. Its unique
skeleton is a K7 with one private leaf for each core vertex.
Write the core and leaf of pair i as c_i and p_i.

## One attachment pair per noncore vertex

A selected leaf p_i cannot meet another core vertex:
two incidences and a length-six path inside K7 produce
a C8. Distinct selected leaves cannot be adjacent: their
two spokes, that edge and a length-five core path produce
a C8. So a selected leaf meets just its own matching pair.

A vertex z outside all fourteen endpoints cannot meet
two different core vertices, by a length-six core path.
It cannot meet two selected leaves, by their two spokes
and a length-four core path. It also cannot meet a core
vertex c_i and a leaf p_j with i≠j, by the p_j spoke and
a length-five c_i–c_j path. All resulting cycles use
distinct vertices because the core paths are simple and
z and the selected leaves lie outside the core. Thus
z sees at most one of the seven matching pairs.

## Consequences

An edge off the core can meet or have a cross edge to at
most two of the seven matched H-spokes, since each endpoint
has at most one attachment pair, including its own pair
if it is a selected leaf. It cannot belong to H. Hence
the seven core vertices form a vertex cover of H.

In particular **every** C8-free strong clique has matching
number at most seven. If there were eight disjoint H-edges,
select any seven; the resulting seven-vertex cover could
not meet eight disjoint edges. This gives an internal proof
of the matching number bound for the C8 case, independent
of the previously cited corrected CCKP paper proof.

If the ambient degree is at most Δ and H has matching
number seven, every H-edge is among the G-edges incident
to the seven core vertices. Their total is at most
7Δ−21: sum the seven degree bounds and subtract the
21 core edges counted twice. Equality forces all these
edges into H and all seven core degrees to equal Δ.
No noncore vertex meets two core vertices, so on its
endpoints H is exactly K7 with Δ−6 private leaves per
core vertex. This does not classify equality when H
has smaller matching number.
