# Exact directed TSP with a supplied structured core

- [One additive type](additive-core-tsp.md): polynomial space, O*(1.85^n) at 90% core.
- [Independent row and column types](block-additive-core-tsp.md): O*(1.995^n) at 90% core with up to eight types on each side.
- [Supplied min-plus factorization](minplus-factor-core-tsp.md): O*(1.960^n) at 90% core and strict sub-four time at 74.7% core for fixed factor count (even a log(n+1)=o(n)), without demanding finite row/column types. Also 2^O(m) times polynomial input size for fixed factor count.
- [A min-plus core plus a bounded-depth DAG](minplus-dag-core-tsp.md): keeps polynomial space and sub-two exact time at 94% core even with arbitrary exceptional prices on a supplied depth-one DAG.
- [Only one typed side](one-sided-core-tsp.md): the same sub-two bound with up to eight row types and arbitrarily many distinct column profiles, or vice versa.
- [No supplied core or types](recognize-typed-core.md): recover the one-sided certificate in (a+1)^m times n^O(a) and polynomial space, and then solve the original exact tour.
- [Few outside vertices](parameter-outside-spill.md): deterministic 2^O(m) times polynomial input size and polynomial space for fixed type counts, where m is the number of vertices outside the core. The one-sided case is in its own report.

Arcs outside the supplied core have arbitrary signed binary weights. The reports include written arguments, exact small-instance replays and supporting Lean checks, not claims about unrestricted directed TSP or fully verified implementations.
