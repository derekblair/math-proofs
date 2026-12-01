# Adaptive exact inward compact cover

**Status:** standalone BigInt verification, not a Lean certificate of these leaves. The signed lattice reduction and the mean-moving deviance monotonicity are already checked separately in Lean.

This replaces the rectangular product in [the original inward mesh proof](DERIVATIVE-INWARD-LOCAL-MESH.md) for intensity `np≥512`, probability `2^-96≤p≤1/2`, and `1/4≤σ=an≤288`. Exact outward reductions are separate; this artifact is only the inward sign at p.

The adaptive splitter considers quarter, half and three-quarter splits along either parameter. It scores candidates by four times the larger directed child bound plus their sum. A terminal box is accepted only when its exact integer bound, including both local lattice corrections and the endpoint atom, is strictly below 735/1000. This gives 388 rectangles in place of 123,120 original grid rectangles, covering exactly the same domain. No claim is made that this subdivision is minimal.

With 8, 16, 32, 64, or 128 cells per half, the 388 rectangles use 45,312 directed one-dimensional quadrature cells instead of 31,518,720 in the previous product, about 696 times fewer. The fixed tree replay checks every split and terminal budget. Its exact largest upper bound is 808131161552/1099511627776, strictly below 735/1000 and 2/e. All acceptance tests use integer arithmetic. The decimal diagnostic is not a proof premise.

```sh
node inward-adaptive-compact.js
```

The next step is a checked real transfer from the probability coordinates to the mean-moving square-root grid, followed by terminal kernel checks. The complete inward cap and the unrestricted theorem are not yet Lean-verified. No priority claim.
