# A positive answer to the three-concurrent-line question for KTS(27)

This gives an explicit **yes** instance for **Problem 8.2** of
Tejasvi Singh Tomar, *Subplanes of order 3 and maximal arcs in
projective planes of order 12* (12 November 2026),
[Hexagon manuscript](https://hexagonmath.org/2611.00389v1),
[PDF, Definition 3.3 and Problem 8.2](https://hexagonmath.org/pdf/2611.00389v1).
The question asks for an abstract Kirkman triple system of order 27
with base parallel classes labelled by PG(2,3), together with pairwise
compatible orthogonal resolutions for **three concurrent lines**.
There is no condition on the numbers of components in the three
graphs. In this example all three are three disjoint 9-point cliques. This witness does not
extend to an order-12 projective plane by the source's Theorem 7.6,
and it neither proves nor disproves the existence of such a plane.
It is a **different** construction from the negative answer to
Problem 8.1. No claim about all other candidates, source priority,
or additional concurrent lines is needed for this existence result.

## The short finite construction

The 27 points are three layers of 0 through 8, numbered 0 through 26.
The first four base classes are intra-layer lines. Their 36 blocks
are shown explicitly by three rows of four parallel classes in
`compact_three.py`. On the 81 pairs (x,y) from the first two
layers, the program lists three 9-by-9 arrays Z, D and E. The entry
Z(x,y) specifies the third-layer point of the triple; 4+D(x,y)
is its base class index; E(x,y) is the index of its class in the
first auxiliary resolution. The arrays are mathematical data,
identified below, and require no solver to use.

The three lines have base class indices `{0,1,2,3}`, `{3,5,8,11}` and `{3,6,9,12}`.
The program labels the common role 3 by the homogeneous projective
point `[1:0:0]`. The three normals are (0,0,1), (0,1,0) and (0,1,1):
they are distinct normalized nonzero vectors, and their simultaneous
orthogonality forces exactly y=z=0, a unique projective point.
It labels the remaining three roles of each line bijectively by
the other points with that normal product zero, and fills the
three roles lying off all three lines by the three unused points.
Thus this is true concurrence, not merely pairwise intersection.

For each of the two remaining auxiliary resolutions, a table of
nine rows gives the first-layer index for one cross triple from
each of the six off-line cross base classes in their number order.
There is at most one triple of that fixed role per first-layer
index. These six triples use six different points in each of the
three layers. In each layer the three remaining points supply one
additional triple. The resulting lists are the 27 auxiliary classes.
The complete 117 triples, all 13 labels, and the 27 classes are
also stored literally in `THREE-WITNESS.json`, so no reconstruction
assumption is needed for the checks.

## Why the literal checks prove the claim

1. The 13 base classes contain nine pairwise disjoint triples each.
   Each of the 351 unordered pairs of points
   lies in exactly one triple. Thus this is a Kirkman triple system.
2. Each of the auxiliary resolutions partitions exactly the triples
   from the nine base classes off its line. Each auxiliary class
   is parallel and contains exactly one triple of each such class.
   These are the orthogonal resolutions in Definition 3.3.
3. Each of the three 9-by-9 pairs of auxiliary resolutions has
   exactly 27 class pairs with intersection zero and 54 with
   intersection one, and no larger intersection. This proves
   all three pairwise compatibility conditions.
4. The 13 homogeneous labels are normalized, distinct and exhaustive.
   The three normalized normals are distinct, define four-role lines,
   and have precisely role 3 as a common projective point.
   Neither intersection counts alone nor a claimed isomorphism
   is trusted in the verification.

`verify_three.py` checks all these conditions independently from the
literal data; it also verifies the three graph component lists and
rejects five mutations. `compact_three.py` regenerates precisely
the same witness without any search input or catalogue download.
`ThreeWitnessData.lean` encodes the same literals with finite types.
The endpoint `ThreeLine.tomar_8_2_exists` asserts the labelled Steiner
system, full base resolution, concurrence of distinct true projective
lines, three orthogonal resolutions, and compatibility. It checks
the finite conditions with ordinary kernel `decide`, not
`native_decide`; see the axiom printout. Lean 4.27.0 and Mathlib
`a3a10db0e9d66acbebf76c5e6a135066525ac900` were used.

## Discovery source and independent scope

The cross arrays were selected by a small compatible-packet search
using the public species representatives for order-9 triples of
mutually orthogonal Latin squares on
[Ian M. Wanless's companion-data page](https://users.monash.edu.au/~iwanless/data/MOLS/).
The mathematical catalogue is Judith Egan and Ian M. Wanless,
*Enumeration of MOLS of small order*, Math. Comp. 85 (2016),
799–824, [DOI 10.1090/MCOM/3010](https://doi.org/10.1090/MCOM/3010).
The source row is representative 41 (counting from 1) in the
maximal-three-MOLS file, with the fifth and fourth array columns
(counting from 1) as D and E, respectively. Only the resulting
mathematical witness is included here, not the source catalogue.
The enumeration is not a trusted dependency and no search
completeness is asserted or needed for a positive result.

Replay from this directory with `MATHLIB_ROOT=/path/to/the/pinned/built/mathlib4 bash replay.sh`, with Lean 4.27.0 on PATH (or set LEAN). The separate `python3 -I -B independently_verify_three.py` checks the witness through an independent bitmask representation.
