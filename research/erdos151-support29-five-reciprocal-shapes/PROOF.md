# Unique exits and the two-edge residual

Use the support-29 excess-six quartet scope of the [sealed reciprocal-cycle reduction](../erdos151-support29-reciprocal-cycle-reduction/PROOF.md). Assume neither degree-nine exception is high to both degree-ten vertices C,D. Let P be the ordinary group with both high parents, p its size, d its number of reciprocal edges, and J=N_F(C)∩N_F(D).

Each vertex in P sends exactly two lows, each with witnesses C,D, and exactly 2d directed sends stay within P. The 2p−2d remaining recipients lie in J outside P and are all distinct. A repeated recipient would have two low slots whose precise witness set is {C,D}. If ordinary, the atlas low-twin rule makes its two high parents C,D, placing it in P. If degree nine, its unique low-twin row likewise makes C,D high, excluded by hypothesis. The degree-ten vertices C,D themselves are not members of J. Thus |J|≥3p−2d.

Each member of P has exactly two C-exclusive and two D-exclusive auxiliary neighbors, so |J|≤8 whenever p>0. If d>0, take a reciprocal edge uv. Their two C-exclusive auxiliary pairs are disjoint: any common auxiliary would give a third witness of the low edge uv, whose exact witnesses are C,D. Thus |N_F(C)∖J|≥4 and |J|≤6, with a symmetric argument at D.

The predecessor gives d≤2 under our no-doubly-high-f9 hypothesis. If d=0, 3p≤8 gives p≤2 (trivial also at p=0); if d=1, 3p−2≤6 gives p≤2, so the group is only P2 with no isolate. If d=2, 3p−4≤6 gives p≤3, so the group is only P3. Thus every such typed word, including 300000,000030,200030,003030, has only these five candidates: empty, singleton, two isolates, P2, P3. Exclusions use only the pinned local charts and associated analytic predecessor, not any ambient property.

The P2 exits, distinct by the first argument, are nonadjacent. Indeed the predecessor's necessary relative path parity says the exterior parent pairs at both exits differ, while the two C-colors are equal for path length one. If the exits are adjacent, the two exterior triangles through C and D force their edge to avoid both colors, impossible. For P3 the two exits are distinct, and in every proper exterior coloring their C-colors are opposite and their D-colors opposite their respective C-colors. No assumption that an exterior coloring is alterable. These are local restrictions; no entire typed exclusion is claimed.

## Control

The literal atlas check records 340 unordered induced high P2 placements with distinct, opposite-missing, nonadjacent exits and 230 high P3 placements with distinct exits that miss the other path vertices. These are necessary local tests, not globally realizable states. Neither one alone eliminates its path shape. The arithmetic pass gives exact possible (p,d) pairs under the stated inequalities. Run `bash replay.sh`. No end-to-end Lean verification is asserted.
