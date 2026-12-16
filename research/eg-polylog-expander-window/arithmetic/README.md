# Exact switch arithmetic in ordinary Lean

Run `lean ExpanderWindowArithmetic.lean` with Lean 4.27.0; it uses Lean's standard library only. The declarations certify bounded binary subset sums, repeated largest shifts, and overlap of intervals whose baselines need not be monotone. Half-length units convert even cycle increments into integer shifts. The graph construction, expansion pruning, Moore-bound terminal selection, and simple-cycle routing in the parent proof are written mathematics, not formalized by this file.
