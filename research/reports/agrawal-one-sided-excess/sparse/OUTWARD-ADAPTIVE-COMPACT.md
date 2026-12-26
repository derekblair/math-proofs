# Adaptive exact cover for the high-intensity outward compact window

**Status.** Exact standalone integer replay of the adaptive terminal cover. The corresponding all-order outward lattice reduction and directed scalar comparisons are Lean-checked separately. This 131-box replay is **not** a Lean certificate.

For the outward signed binomial KL derivative, let the rare-event probability be (p\in(0,1/2]), (B=np\ge512), and (\tau=aB). The [earlier continuum and lattice argument](DERIVATIVE-BOTH-SIGNS-512.md) verifies the sharp (2/e) cap analytically and by integer quadrature on the compact window. The present replay covers the same outward bound over (p\in[0,1/2]) at the level of the interval enclosure, and (\tau\in[3/2,60]). The (p=0) row is the exact Poisson-limit lower corner, not a claim about a binomial with (np\ge512) and (p=0).

The uniform mesh has 14,976 parameter rectangles in this restricted window. Starting with the whole domain, the new procedure accepts a rectangle only when the **exact** enclosure of the full normalized derivative is below (73/100). Otherwise, it chooses an interior bisection using exact bounds on both sets of children. Per leaf it takes the minimum of the global lattice error and nine local errors, and keeps the endpoint atom separate. The same one-dimensional quadrature uses 512 cells. This yields 131 terminal rectangles, about 114 times fewer acceptance checks. The exact maximum enclosure is (802550365699/1099511627776<73/100<2/e).

Run the cold replay:

```sh
node outward-adaptive-compact.js
```

The embedded tree records only split coordinates and the chosen local error per leaf. Cold replay verifies the root domain, each interior split, exact bounds for every leaf, and the total area in original grid coordinates. The generator is optional (`--generate`). All comparisons for acceptance use BigInt, including the integral sum, directed root, lattice terms, and atom. The printed decimal is diagnostic only.

A [separate Lean route](SharpKLOutwardFirstGrid.lean) verifies the original outward derivative for all (B\ge512), (0<p\le1/2) and (0\le\tau\le3/2). It uses the analytic result through (4/5) and a single parameter box with 32 quadrature cells for the remainder. The 131 terminal boxes above and the region (\tau>60) are not yet kernel-certified by these modules. No priority claim.
