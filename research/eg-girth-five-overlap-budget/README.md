# Girth-five hexagon incidence and pentagon budgets

- `ChartGates.hex_pair_proper_or_348` proves that two simple hexagon rings
  in a subcubic graph with no repeated unordered wedge intersect properly
  or give an actual simple cycle of length 3, 4, or 8. At ordinary girth
  five, absence of C8 discharges the overlap premise. The new finite atlas
  uses the Lean compiler. The analytic proof and independent exact chart
  reconstruction are included.
- `PentagonSideBudget.weighted` derives the global side allocation from
  the local allocations and the exact side-matching involution, rather
  than assuming the global bound. `girth_five_euler` derives the 11 and 14
  coefficients for clean and dirty pentagons. The new budget lemmas use
  ordinary Lean.

The two pieces are useful inputs, not a mechanically integrated girth-five
theorem. The local clean-pentagon flower and dirty-long allocation remain
geometric premises at this checkpoint. No claim of the general
Erdős–Gyárfás conjecture.

Run `LEAN=lean bash replay.sh` with Lean 4.27 and pinned Mathlib
a3a10db0e9d66acbebf76c5e6a135066525ac900.
