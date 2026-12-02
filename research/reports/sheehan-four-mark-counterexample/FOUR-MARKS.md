# Four disjoint prescribed edges can force a unique Hamilton cycle
A simple quartic graph can be the edge-disjoint union of two Hamilton cycles and nevertheless have exactly one Hamilton cycle through a prescribed matching of **four** edges. The smallest order in this model is 11. This disproves only the four-mark strengthening of Hamilton-cycle multiplicity, not Sheehan's conjecture or the separate three-disjoint-mark question.

On vertices 0 through 10, take the red cycle in numerical order and the blue cycle

    0 2 4 7 3 8 10 6 9 1 5 0.

The two cycles have disjoint edge sets. Prescribe red edges {0,1}, {3,4}, {6,7}, {8,9}. There are 86 undirected Hamilton cycles in their union, but only the red cycle contains all four. Deleting one prescribed edge leaves respectively 14, 7, 5 or 2 Hamilton cycles through the other three, in the displayed order of the removed edge. Thus this particular obstruction genuinely requires all four marks.

## Independent exact checks
Each undirected Hamilton cycle containing {0,1} has exactly one oriented cyclic listing starting 0,1. Lean enumerates all continuations with unused vertices and available edges, and proves the enumeration complete by induction on a valid continuation. It filters the remaining three edges and verifies that only the red listing remains. This proves uniqueness of the specified normalized listing, not an unverified external solver answer. It also checks that both displayed cycles are vertex listings and have disjoint edge sets, and that the prescribed vertices are distinct.

For minimal order, relabel the displayed red Hamilton cycle as the numerical cycle. Enumerate every blue vertex permutation starting at 0, retain one orientation, and discard any overlap with red. A first exact C++ checker contracts each marked edge into an oriented two-vertex block, fixes the orientation of the first block to remove reversal, and searches paths in the resulting block set. It saturates at two: this is sufficient to establish either uniqueness or a second distinct listing. A second independent checker does not contract any edge. It lists undirected Hamilton cycles by a vertex path recurrence, accumulates the mask of red edges used, then obtains every prescribed-mask count by the subset zeta transform. Both checks agree:

| Order | Blue cycles with labeled red fixed | Four-edge matchings per red | Graph–matching checks |
|---|---:|---:|---:|
| 8 | 177 | 2 | 354 |
| 9 | 1,553 | 9 | 13,977 |
| 10 | 14,963 | 25 | 374,075 |

A matching of four edges cannot occur below order 8. The minimal-order result uses independent computational replays, not a full Lean proof of the entire small-order census.

[Thomason's two-edge theorem](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf) forces another decomposition with two specified edges together when one such decomposition exists. It does not force four edges together. The example here is stronger than a failure of decomposition parity: no alternative Hamilton cycle through all four exists even if the complement need not be Hamiltonian. No first-publication priority is asserted.
