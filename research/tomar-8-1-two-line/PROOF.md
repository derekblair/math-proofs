# Compatible resolutions can have a connected two-line graph

This answers **Problem 8.1** of Tejasvi Singh Tomar, *Subplanes of order
3 and maximal arcs in projective planes of order 12* (12 November
2026), [Hexagon manuscript](https://hexagonmath.org/2611.00389v1),
[PDF §§3, 8](https://hexagonmath.org/pdf/2611.00389v1). Definition
3.3 and Problem 8.1 refer to an **abstract** Kirkman triple system
of order 27 with parallel classes labelled by the points of
PG(2,3). They do not require an ambient order-12 projective plane.
We construct two distinct lines with compatible orthogonal
resolutions and with the corresponding graphs having component
orders (9+9+9) and (27), respectively. Take the connected
one as the line named (L) in the question. This is a counterexample
to that proposed sufficient two-line condition. It does **not**
give a projective plane of order 12, exclude one, resolve the
three-line question, or contradict the theorem about all 13 lines.
A targeted current source search found no earlier solution or
counterexample; literature priority is not certified by Lean.

## Direct construction

Use three disjoint copies of the point set V = F₃², called layers 0, 1 and 2. The row matrices are

`A = [[0,1],[1,1]]`, `B = [[0,2],[2,1]]`.

For each x,y in V take the cross triple with points x in layer 0, y in layer 1, and z = x+y in layer 2. Give it the labels d = y−Ax and e = y−Bx. Include all 12 affine lines within each layer as internal triples. Same-layer pairs determine their affine line, and any pair in distinct layers determines its cross triple from z = x+y. Thus this is a Steiner triple system.

The 9 cross base classes are fixed d, and are parallel since A and I+A are invertible. The other four base classes are defined by choosing the three lines in each layer according to their direction in the table:

| Layer | Class 0 | Class 1 | Class 2 | Class 3 |
| --- | --- | --- | --- | --- |
| 0 | (0,1) | (1,2) | (1,1) | (1,0) |
| 1 | (1,0) | (1,2) | (1,1) | (0,1) |
| 2 | (0,1) | (1,2) | (1,0) | (1,1) |

Each row has all four directions. Thus all 13 classes are parallel and together partition the triples.

Number the cross classes 4+3u+v for d=(u,v), using representatives 0,1,2. In PG(2,3) choose L₀ with homogeneous z=0 and L₁ with homogeneous y=0. Label their common point by class 3, the other points of L₀ by 0,1,2, those of L₁ by 4,5,6, and the remaining six points by 7 through 12. These homogeneous coordinates are separate from the layer coordinates. The source and JSON fix one such bijection.

**Resolution for L₀.** Fix e. Its nine cross triples are parallel since B and I+B are invertible, and there is one per d since e−d=(A−B)x, with A−B invertible. The resulting nine classes partition exactly the blocks from base classes off L₀.

**Resolution for L₁.** Index its classes by s=(a,b) in V. Each class includes one cross triple for every d=(u,v) with u=1 or 2 and v in F₃. Set its first coordinate to

`x = (a+2(u−1)−vb, ub+u−1+v)`

and put y=Ax+d, z=x+y and e=y−Bx as before. For fixed a,b,u the x,y,z,e coordinates each traverse an affine line as v varies. The directions of these lines and the differences between their v=0 basepoints, from u=1 to u=2, are:

| Coordinate | Direction p | Difference delta | det(p,delta) |
| --- | --- | --- | --- |
| x | (−b,1) | (2,b+1) | −b²−b−2 |
| y | (1,2−b) | (b+2,b) | b²+b−1 |
| z | (1−b,−b) | (b+1,2b+1) | 1+2b−b² |
| e | (−1,1+b) | (−b,1) | b²+b−1 |

All determinants are nonzero for b=0,1,2. Therefore the six cross triples have distinct points in every layer and different e labels. Add the internal triple on the third parallel line in each point layer, covering exactly the three points not yet used. By the direction table the three new triples have class numbers b, b+1 and b+2 modulo 3 in layers 0,1,2 respectively. Each auxiliary class is therefore parallel and meets exactly the nine off-line roles.

For each fixed u,v, the map (a,b) to x has determinant u and is invertible, so these classes partition the selected cross roles. For fixed b, varying a translates the three sets of missing points along (1,0), (0,1) and (1,1) respectively. Their determinants with the corresponding directions are −1, 1, 1, so the missing lines exhaust each internal role as a varies. This proves orthogonality for L₁. A class of L₀ contains only cross triples at one e, whereas the six cross triples in each L₁ class have distinct e. Thus the resolutions are compatible.

**Connectivity.** The graph for L₀ has the three layers as complete components. The graph for L₁ has cross edges from d=(0,v) and internal edges from direction class 3. In layer 2 the internal lines have direction (1,1) and are distinguished by z₂−z₁. For each layer-0 point x, its three corresponding layer-2 neighbors have z₂−z₁=x₂+v, one in each line. Every layer-0 point therefore reaches all of layer 2. Every layer-1 point has a layer-0 neighbor by invertibility of A, choosing v=0. Thus the L₁ graph is connected, not three disjoint cliques of size 9.

## Independent and Lean checks

* `WITNESS.json` stores all 117 literal triples, the thirteen PG
  labels, and the 18 auxiliary classes.
* `explicit_formula.py` directly regenerates the witness without
  using any search inputs; it agrees with the literal lists up to
  the order of classes within an auxiliary resolution.
* `verify_witness.py` separately checks the defining pair,
  partition, projective-label, and compatibility conditions on the
  literal witness. All 81 compatibility cells are checked: 27 have
  intersection zero and 54 have intersection one. The verifier
  independently computes both graph component decompositions and
  rejects five specified data mutations.
* `WitnessData.lean` encodes the same literal triples over finite
  types and a rooted spanning-tree certificate. The endpoint
  `TwoLine.tomar_8_1_counterexample` in `TwoLineProof.lean` checks
  every hypothesis and proves there is no closed 9-point
  component around the root of the second graph. The supporting
  lemma `TwoLine.second_connected` proves actual path reachability
  from point zero to each point; its proof is an induction on the
  length rank of a parent sequence. The computations use ordinary
  Lean `decide`, not `native_decide`. See the axiom receipt.

The formalization uses Lean 4.27.0 and Mathlib commit
`a3a10db0e9d66acbebf76c5e6a135066525ac900`. The search code
is not a trusted dependency; the fact can also be verified by
the direct elementary proof above.

Replay from this directory with `MATHLIB_ROOT=/path/to/the/pinned/built/mathlib4 bash replay.sh`, with Lean 4.27.0 on PATH (or set LEAN). The separate `python3 -I -B independently_verify.py` checks the witness through an independent bitmask representation.
