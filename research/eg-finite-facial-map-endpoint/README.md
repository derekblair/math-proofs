# Deriving Euler and incidence counts in a finite facial map

Lean theorem `ChartGates.dyadic_of_finite_face_incidence` takes a finite cubic Mathlib graph and a finite family of cyclic facial lists, each of length at least six. It requires the stated hexagon intersection and wedge incidence rules and exactly two boundary occurrences of every physical edge. The canonical map from list-side positions to the actual graph edge set, its two-point fibers, and the cubic degree-sum theorem derive both incidence and Euler counting identities, with χ defined as the number of vertices minus edges plus facial lists. The theorem produces an actual simple 4-, 8-, or 16-cycle when n > 56 max(0, −χ).

No separate Euler or incidence equations, selected opposite corner, or orientability assumption. Nonhexagonal faces need not be simple. The new lemmas use standard Lean axioms only; the endpoint inherits compiler trust from the earlier finite atlas. Automatic proper intersections and extraction from a minimum-genus embedding remain a written argument. No resolution of the unrestricted Erdős–Gyárfás conjecture or priority claim for planar subclasses.

Run `LEAN=lean bash replay.sh` with Lean 4.27 and Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900.
