# EG e27 sector: linear rim arithmetic

A foot comprises a seat in a linear segment of n≤24 seats and a depth≤2. If the sum of two depths and the rim distance is at least 27, the segment has 24 seats, both depths are 2, and the seats are the two opposite extremes. For nonempty available-foot families with every cross-pair allowed, each family occupies a single extreme; an injective foot projection therefore admits at most one choice. Two matched pairs cannot both meet the threshold if the feet of the first ends are consecutive.

The geometric source of allowable feet, validity of the deck inequalities, and application to off-rim edges in embedded graphs are assumed, not formalized here.

Pinned Lean 4.34.1 / Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Set LEAN_PATH to the local output and installed Mathlib dependencies, then run `lean -o EGE27Sector.olean EGE27Sector.lean` and independently `lean Audit.lean`.
