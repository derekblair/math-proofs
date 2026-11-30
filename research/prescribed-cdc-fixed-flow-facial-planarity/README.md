# When every fixed 8-flow keeps a tree-complement circuit

**Theorem.** Let G be a finite simple cubic graph with a proper
3-edge-coloring, and let C be a circuit whose edge complement T is a
spanning tree. The following are equivalent:

1. For **every** nowhere-zero F₂³-flow on G, the fixed-flow
   two-element edge-label construction admits a lift in which C is
   one circuit component of a color class.
2. G has a planar embedding in which C is facial.
3. For every edge of T, the two leaf sets of its split are contiguous
   intervals of the cyclic order supplied by C.

The restriction to 3-edge-colorable G is used only for the
obstruction (1 implies 3). The result concerns the quantifier
“every fixed flow”, not the existential prescribed-C circuit-double-cover
problem.

## Proof

The vertices of C have degree one in T, and all other vertices
have degree three in T, so the leaf set is exactly V(C).
A planar drawing with C facial places T in a disk whose boundary
meets those leaves in the order of C. If a T-edge split is not
an interval split, call four leaves alternating in the boundary
order a,b,c,d, with a,c on one side and b,d on the other. The
two T-paths a–c and b–d are vertex-disjoint, contradicting the
disk separation of paths with alternating endpoints.

Conversely, if every split has interval leaf sets, root T at a
chosen leaf and cut the leaf order at that leaf. Each rooted
subtree not containing that root has a consecutive interval of
the remaining linear order. Sibling intervals are disjoint and
their order specifies the rotation of the children. Embedding
the two child subtrees in their respective disjoint disk sectors
and joining them at their parent proves inductively that T has
the requested boundary leaf order. Adding C on the boundary
gives a facial embedding. This is the classical circular ordering
criterion for a tree, cf. [Semple and Steel](https://www.math.canterbury.ac.nz/~c.semple/papers/SS06.pdf).
In fact, under the spanning-tree complement hypothesis, in *any*
plane embedding T lies wholly on one side of C: a T-path cannot
cross C at a leaf. So facial planarity here is equivalent to ordinary
planarity.

If C is facial, any F₂³-flow on the primal graph is a difference
of potentials on the faces. For example, choose a base face and
integrate the flow along dual walks. The integral is well-defined:
a closed dual walk is a sum of dual circuits, each crossing a cut
with zero total primal flow. Assign to every edge the unordered pair
of potentials on its two incident faces. The pair has the required
difference and has two distinct labels. At a cubic vertex the three
incident face corners have distinct values (their adjacent differences
are nonzero), and every label there appears zero or twice. Around C
the potential of its face is a common label, and at each vertex of C
it cannot appear on the third edge. This shows 2 implies 1.
The local triangle classification in the preceding fixed-flow
obstruction packet shows that this valid pair assignment is precisely
a lift in the sense of the fixed-flow construction.

It remains to prove 1 implies 3. Take an alternating quartet
a,b,c,d from a noninterval T-edge split as above. Let D be the
simple circuit consisting of the C-arc from b to d containing a
but not c, together with the T-path from b to d. The paths
a–c and b–d are disjoint. Write δ for the scalar binary flow of D.
A proper 3-edge-coloring supplies a nowhere-zero F₂²-flow h on G
by identifying the three colors with its three nonzero elements.
Consequently f=(h,δ) is a nowhere-zero F₂³-flow.

Suppose this f admits a lift retaining C. At each leaf of T, order
the two C-edges first and last in the local triangle, so the offset on
the T-edge projects to the common δ-value of the C-edges there. The
translation t at every such leaf must equal the label s of C.
At all internal vertices of the a–c tree path the δ-values on all
incident edges are zero: the path avoids D, and the two zero values
on the path force the third to be zero by conservation. Hence all
local offsets at these internal vertices project to zero. The
gluing equation, projected to the δ-coordinate on each path edge,
has zero coefficient for the edge switch (since δ=0 on the path).
Thus the inner translations have a common δ-coordinate. The two leaf
offsets must agree because both leaf translations equal s. But the
offset is 1 at a (both C-edges lie in D) and 0 at c (neither belongs).
This contradiction supplies a particular fixed flow which cannot
lift; it does not require that every other fixed flow fail.

The obstruction works without a global 3-edge-coloring whenever
the chosen δ can be extended to a nowhere-zero F₂³-flow. Equivalently,
contract each connected component of D and find a nowhere-zero F₂²-flow
outside D: a lift of its two coordinates exists by routing the balanced
demands within the components of D, where δ=1 ensures nonzero labels.
This is a conditional extension, not a claim about arbitrary
non-3-edge-colorable G.

## Verification boundary

Lean proves the algebraic shared-pin obstruction on any path and the
underlying telescoping identity with no extra axioms. The geometry and
planar-dual argument above are written mathematics, not a fully
formalized Lean graph theorem. The separate Python replay checks the
crossing-circuit construction and the literal fixed-flow obstruction for
a finite family of cubic caterpillar tree complements: in all 2,955
leaf orders (up to reversal and rotation), it independently identifies
62 compatible orders by tree rotations and constructs an obstructed
flow on each of the other 2,893. This does not
stand in for the written general proof. See also the [unrestricted
July 2026 construction](https://cdn.openai.com/pdf/04d1d1e4-bc75-476a-97cf-49055cd98d31/cdc_proof.pdf)
and [the different five-label fixed-flow criterion of Hušek and Šámal](https://arxiv.org/abs/2607.24724).
