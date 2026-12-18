# Exact mixed-star obstruction

For every integer m>0, the oriented star tested has m+2 vertices: one center, one incoming leaf and m outgoing leaves. The containment predicate literally lists distinct leaves and constrains only the star edges. It is non-induced. This module uses a finite Boolean tournament on a duplicate-free vertex list, or the whole Fin(2m) vertex type. It needs no Mathlib.

- `mixed_iff_degreePattern`: the literal star exists exactly when a vertex has an inneighbor and outdegree ≥m.
- `double_score`: twice the induced outdegree sum plus the number of vertices is the square of that number, proved by removing one vertex and counting all its incident arcs once.
- `avoid_iff_source_regular`: at order 2m, avoidance holds exactly when there is a universal source such that its deletion leaves every vertex with outdegree m−1. `finite_avoid_iff_source_regular` instantiates this on Fin(2m).
- `source_unique`, `avoid_reverse_iff_sink_regular`: uniqueness and the exact sink/regular indegree dual.
- `mixed_of_large`: every host of at least 2m+1 vertices contains the star.

In the necessity direction the degree-sum identity produces a vertex of outdegree ≥m; avoidance forces it to be a source. Every other vertex now has an inneighbor, so has outdegree at most m−1. Deleting the source does not change these outdegrees; the degree-sum identity on the remaining 2m−1 forces them all to equal m−1. The converse follows directly. The exact source+regular characterization does not separately construct a regular tournament at each parameter.

Standalone source SHA-256 a4490572db4e74354c10fcdcad375272fde34b021eec4e51d2d6a9fd444b1184. Run `lean -j1 --stdin < MixedStar.lean` using Lean 4.34.1. Actual read-only Nibbles replay passed, no native decision or sorry, and the printed axioms are standard only. This is combinatorics, not a formalization of the larger Sumner census or median method.
