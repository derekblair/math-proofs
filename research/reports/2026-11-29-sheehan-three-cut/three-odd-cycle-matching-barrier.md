# Three complementary odd cycles already obstruct the interval test

The [two-cycle complement proof](sheehan-matched-intervals.md) always provides a green-matched red interval when the complementary factor contains exactly two cycles and at least one is odd. Three cycles do not suffice for this proof method, even in a 4-edge-connected quartic graph.

Take three green pentagons on the consecutive label blocks 0–4, 5–9 and 10–14, with the natural cyclic order in each. Take the red Hamilton order
    7,14,11,1,3,8,5,13,10,0,12,4,2,6,9.
Red and green edges are disjoint. Every nonempty red interval induces an odd component in the green graph, computed by exhaustive exact checks. No proper red interval is green-closed, hence no two-edge cut is possible: every nontrivial quartic cut is even and both edges in any putative two-edge cut would have to be red. There is nevertheless a different explicit Hamilton cycle,
    0,1,2,3,4,12,11,14,7,6,9,8,5,13,10.

The companion Lean kernel certificate verifies no matching and no green-closed proper interval for all 210 proper windows, and the two labeled Hamilton cycles. The full interval has odd order by inspection and cannot have a perfect matching. The independent Python replay counts components of all 225 interval descriptions (including the 15 full rotations) and checks connectivity after each of the 435 pairs of edge deletions. This certifies failure of the red-interval matching method, not of the general three-cycle existence question or Sheehan's conjecture.
