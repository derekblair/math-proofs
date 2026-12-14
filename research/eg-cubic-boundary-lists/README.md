# From cubic boundary lists to actual power-of-two cycles

Lean theorem `ChartGates.dyadic_of_cubic_boundary_lists` takes a finite cubic Mathlib graph of girth at least six and a finite family of cyclic boundary lists. Every list follows actual graph edges, has length at least six and is cyclically nonbacktracking. Each actual graph edge occurs exactly twice, counted with multiplicity across all the boundary lists. Define χ as |V|−|E|+|F|. If n > 56 max(0, −χ), there is a genuine simple cycle of length 8 or 16.

The proof derives short-face simplicity, the alternate face at a hex edge, side multiplicity, unique wedge ownership, proper hex intersections, and both Euler and incidence counts. No separate map-level or topological incidence package is assumed. Long boundaries may repeat vertices or edges. The new lemmas use standard Lean axioms; the endpoint inherits the compiler axioms used by the two prior finite atlases. Deriving a boundary-list family from a minimum-Euler-genus topological embedding is still a written argument. This does not resolve the unrestricted Erdős–Gyárfás conjecture.

Run `LEAN=lean bash replay.sh` with Lean 4.27 and Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900.
