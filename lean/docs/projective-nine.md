# Dyadic cycles in projective cubic maps

[Paper](../../preprints/projective-nine/paper.pdf) · [Source](../../preprints/projective-nine/paper.tex) · [Lean umbrella](../MathProofs/ProjectiveNine.lean) · [Verification](../../VERIFY-169.md) · [Original claim](../../research/erdos-gyarfas-projective-nine-unmarked-complete/README.md)

In a finite connected simple cubic graph embedded polyhedrally and cellularly in the real projective plane, count the vertices on **no triangular face**. If there are at most nine, the graph contains a simple cycle of length 4, 8 or 16. The order of the graph is unrestricted. The claim concerns this class of maps. The general Erdős–Gyárfás conjecture remains outside its scope.

## Public statement

Import `MathProofs.ProjectiveNine`. The graph theorem in [Main](../MathProofs/ProjectiveNine/Main.lean) can be applied as follows.

```lean
import MathProofs.ProjectiveNine

open ProjectiveNine

example {F V : Type} [DecidableEq F] [DecidableEq V] [Fintype F] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Facial G F) (cubic : G.IsRegularOfDegree 3)
    (euler : Fintype.card V + Fintype.card F = G.edgeFinset.card + 1)
    (few : C.outside.card ≤ 9) :
    ∃ x, ∃ w : G.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) :=
  projective_nine G C cubic euler few
```

The face index type is `F`. A [`Facial G F`](../MathProofs/ProjectiveNine/Facial.lean) gives a closed Mathlib walk at a chosen base for each face. Each walk satisfies `IsCycle`. Every edge occurs on at least two distinctly indexed walks. Distinct walks share at most two vertices, counted using the sets of vertices in their supports. `C.outside` filters the original vertices by requiring every face containing the vertex to have length different from three. A nonfacial triangle has no effect on that filter.

A polyhedral cellular embedding supplies these data. Take one traversal of each simple boundary. Each edge has a face on both sides. Repetition of the same face would repeat the edge on its boundary. Proper intersections give the two-vertex bound, and the real projective plane gives Euler characteristic one. Choices of base and direction are local to each boundary. Global connectedness can be dropped in the formal theorem. Its scope starts at the finite map, with no library of topological surfaces or classification of embeddings required.

## From facial walks to a smaller map

* [Sectors](../MathProofs/ProjectiveNine/Sectors.lean) and [Incidence](../MathProofs/ProjectiveNine/Incidence.lean) recover the three sectors at each vertex. Each face there uses two distinct neighbors among three. Two different faces cannot use the same pair. Double edge coverage forces all three pairs. Face adjacency recovers exactly `G.Adj`, and the degree sum gives `|V| + 2 = 2|F|`. The lemma `Facial.marks` transports the count, including the fact that a simple cycle's support set has its length as cardinality.
* [Frame](../MathProofs/ProjectiveNine/Frame.lean) records that incidence structure. The alternative entry point `incidence_cycle` accepts a frame and its adjacency correspondence. `map_cycle` works directly with the incidence relation.
* [Pieces](../MathProofs/ProjectiveNine/Pieces.lean) and [External](../MathProofs/ProjectiveNine/External.lean) use the absence of a 4-cycle. The original triangular faces are disjoint. Shrink each to a marked vertex and keep each outside vertex as a singleton. An external edge is unique between its two pieces. Distinct neighbors use distinct vertices of a triangle.
* [Shrink](../MathProofs/ProjectiveNine/Shrink.lean), [Valence](../MathProofs/ProjectiveNine/Valence.lean) and [Euler](../MathProofs/ProjectiveNine/Euler.lean) construct the new map, including its incidences, rim connectivity, Euler count and the edges lifting each adjacency. A surviving rim with `d` vertices and `u` singletons had length `2d − u`. In particular, no triangular rim of the quotient consists entirely of singletons.

## Which cycles are tested?

[Transport](../MathProofs/ProjectiveNine/Transport.lean) and [Interval](../MathProofs/ProjectiveNine/Interval.lean) prove that any simple quotient cycle with these counts lifts to all integer lengths in **[2d − u, 3d − 2u]**. At each marked vertex independently choose the one-edge or two-edge route in its triangle. Under the contrary assumption the interval must avoid 4, 8 and 16, and `u ≤ min(d, 9)`.

[Routes](../MathProofs/ProjectiveNine/Routes.lean) records the internal vertices of a walk with no internal repetitions. [Detour](../MathProofs/ProjectiveNine/Detour.lean), [Polygon](../MathProofs/ProjectiveNine/Polygon.lean) and [Regions](../MathProofs/ProjectiveNine/Regions.lean) construct four kinds of simple boundaries. [Graph](../MathProofs/ProjectiveNine/Graph.lean) proves that the final closed trace gives a Mathlib `Walk.IsCycle` of the stated length.

| Boundary | Vertex set |
| --- | --- |
| One face | Its rim |
| Two faces through a vertex | The union of the rims, traversed without the shared edge |
| Three faces through a vertex | The union with the common vertex removed |
| Two disjoint triangular faces attached to another rim | The original rim and the third vertex of each triangle |

[Palette](../MathProofs/ProjectiveNine/Palette.lean) classifies short faces by `(d,u)`. For `d ≥ 9`, type 16 has `2d ≥ 17 + u` and type 17 has `2d < 17 + u` and `u ≥ 6`. [Patches](../MathProofs/ProjectiveNine/Patches.lean) tests the three sorted face types at each vertex and its unmarked bit. The neighboring bits witness the necessary short-face, pair and triple tests. Omitting tests that need the exact length of a long face can only enlarge the candidate list.

A **special** vertex is an unmarked vertex on a quotient triangular face. Every such face has exactly one, and the triangles are disjoint. [Ears](../MathProofs/ProjectiveNine/Ears.lean) shows that types 7, 11, 14, 15 and 17 have at most one special vertex per rim. Two would permit successive detours giving counts `(d+1,u)` and `(d+2,u)`, incompatible with the interval test.

## The finite contradiction

[Counting](../MathProofs/ProjectiveNine/Counting.lean) and [Accounts](../MathProofs/ProjectiveNine/Accounts.lean) double count slots, their unmarked and special subsets, and pairs of slots. A bound of `k` faces of one type limits how often a face of any type can meet them. [Pentagons](../MathProofs/ProjectiveNine/Pentagons.lean) excludes the case in which every face has type 4. The two marked vertices and their neighbors would cover ten vertices with at most eight.

[Charge](../MathProofs/ProjectiveNine/Charge.lean) defines precisely which rows may be used. [Checker](../MathProofs/ProjectiveNine/Checker.lean) proves soundness by adding valid inequalities and splitting integer counts at successive thresholds. Each leaf must produce a positive constant and nonnegative coefficients for every face type and vertex record. Such a sum cannot be nonpositive.

[Cache](../MathProofs/ProjectiveNine/Cache.lean) checks the 394 records against the full enumeration by kernel reduction. [Certificates](../MathProofs/ProjectiveNine/Certificates.lean) supplies 33 leaves and an exhaustive tree. The kernel checks each combination, its signs and its branch assumptions. No linear programming solver, coverage assertion, input file, order bound or earlier eight-vertex theorem is needed as an assumption. The paper works out the first leaf in full.
