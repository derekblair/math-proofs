# Two exterior components impose new joint dyadic lengths

Use the notation and minimal-counterexample hypotheses of [the disconnected exterior certificate](../erdos-gyarfas-disconnected-exterior/PROOF.md): the original graph has minimum degree three and no dyadic cycle, has order (2|F|+13), and its exterior (F) consists of two disjoint connected two-poles (X,Y) with portal separation at least three. Write (S_X,S_Y) for their sets of actual simple terminal path lengths and (S=S_X+S_Y). The notation (D) denotes powers of two starting at four. The three possible outer pairings have the following one- and two-excursion forbidden shifts:
 
| pairing | single | double |
| --- | --- | --- |
| same-side | 4,6,7 | 6,9 |
| matched | 3,6,7 | 8 |
| unmatched | 3,5,6,8 | 6,8,9 |

## Joint closure theorem

In all three pairings, ((S+j)\cap D\ne\varnothing) for each (j=0,1,2,3,4). In the matched pairing this also holds for (j=7), and in the unmatched pairing for (j=5,7). The paths realizing different shifts need not agree.

For shifts 0 to 3, join the two components at both ends. For 0, identify the two corresponding pairs of portals; for 1, identify one pair and connect the other by an edge; for 2, connect the pairs by separate edges; for 3, replace one of those edges by a length-two path. These graphs are simple: the components initially have disjoint vertex sets, their portal ends are distinct and not adjacent, and new identifications do not create parallel edges. Apart from the fresh midpoint for shift 3, every vertex has degree at least three. In the one-defect case take two disjoint copies and identify only the midpoint, making that vertex degree four. Any simple cycle stays within one copy. Every construction has strictly fewer than (2|F|+13) vertices. By minimality, a dyadic cycle exists. Its portions inside (X,Y) are nonempty simple portal paths since an original component has no dyadic cycle and each portal has just a single attachment (or is identified). The new cycle has length (x+y+j).

For the other shifts, the connector is specified by its internal edges and the neighbors of portals (X_0,X_1,Y_0,Y_1), in that order. For the last column, list the connector's standalone cycles, the shifts for excursions into X only and Y only, and the shifts for two excursions.
 
| use | internal edges | portal neighbors | (standalone; X; Y; both) |
| --- | --- | --- | --- |
| same-side +4 | 01,02 | 1,2,1,2 | none; 4; 4; 4 |
| matched/unmatched +4 | 01 | 0,1,0,1 | none; 3; 3; 4 |
| matched +7 | 03,04,12,14,23 | 0,3,1,2 | 5; 3,6; 3,6; 7 |
| unmatched +5 | 01,04,12,13,23 | 2,4,3,4 | 3; 5,6; 5,6; 5,6 |
| unmatched +7 | 01,04,12,13,23 | 0,4,2,4 | 3; 3; 5,6; 6,7 |

Each portal receives one added edge. Every connector vertex has degree at least three except possibly one degree-two vertex, at which one can double the graph as above. Size is at most (2(|F|+5)<2|F|+13). The exhaustive miniature check in the replay verifies the table by replacing each pole with a tagged edge of weight zero, then enumerating simple cycles using at most one traversal of each tag. This counts offsets rather than assigning independent physical paths to arcs within a pole. In the actual graph any cycle visiting a pole must use its simple portal path, so the abstraction is exact. No standalone connector length is dyadic. Every single-excursion entry, and every unwanted double entry, is already forbidden by an old scaffold shift. Thus a dyadic cycle in the smaller construction realizes the desired shift.

## Unmatched small-order consequence

If both components have order at most 28, call the 8-cap and 16-cap components (A,B) as before. Their known actual portal lengths include ({4,6,15}) and ({12,14,16}), respectively. The old single and double shifts with these actual lengths give the following supersets:
 
[
 S_A\subseteq{4,6,15,16,17,18,19,20,21,22,23,25},qquad
 S_B\subseteq{7,12,14,15,16,21,23,25}.
]

The new exact shift 7 forces (x+y=25): the lower dyadic possibility 16 needs sum 9, below the minimum 11; the next power after 32 is 64, larger than the maximum (25+25+7). The only pairs summing to 25 are ((4,21)) and ((18,7)). These are disjunctive, not simultaneous, constraints.

If (B) contains length 21, the forced-route replay excludes (B) orders 24 through 26 using the length-21 route and the three known partner lengths. Smaller orders were already excluded by the independent order-107 certificate (which uses the length-16 route in B). Therefore (|B|\ge27) in this subcase, and its other bound (|A|\ge23) gives (|F|\ge50).

If (A) contains length 18 and (B) contains 7, use all four known B paths as partner restrictions. The replay excludes A orders 23 through 25 with the length-18 route. Hence (|A|\ge26) in this subcase, and the previous (|B|\ge24) again gives (|F|\ge50). Each check is exactly the same necessary-degree test as in the previous certificate: choose an induced outside graph (here at most six outside vertices), enumerate all its allowed attachments by actual distances along the fixed route, and reject if any remaining degree deficit cannot be covered by an individual allowable chord. All exclusions are monotone under adding omitted edges.

If either component has order at least 29, the independent all-two-pole threshold 21 gives (|F|\ge50) without the small-window argument. Thus every minimal counterexample with the specified **unmatched disconnected exterior** has order at least **113**. This is not an exclusion for the other disconnected pairings or arbitrary order; it is an exact finite check plus a structural proof, not a Lean proof.
