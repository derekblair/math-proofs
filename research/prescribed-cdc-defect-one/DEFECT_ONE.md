# A single deleted leaf edge: exact circuit closure

Let G be a finite simple cubic graph and S a disjoint union of prescribed
simple circuits such that T = G − E(S) is a spanning tree. The vertices of
the circuits are exactly the leaves of T. Write H = G/S for the graph
contracting each prescribed circuit to a vertex. Remove a leaf edge
e* = wu of T (u is the prescribed-circuit leaf). Suppose H − e* has a
nowhere-zero flow q in the additive group F₂².

**Conditional lemma.** Choose one starting palette element per prescribed
circuit and integrate q across it, treating the missing leaf's demand at u
as zero. The resulting 4-color lift on G − e* uses each tree edge in two
colors and each prescribed edge in one. If u and w lie in the same
component of the lifted color common to both prescribed edges at u, then
G has a 6-cycle double cover containing every prescribed circuit.
In general, being in the same color does not suffice: its circuit
components may differ. There is no assertion that an eligible e* or
a closing choice of starting colors always exists.

### Proof

At each original leaf let its F₂² demand be the value of its incident tree
edge, or zero at u. The sum of demands on a prescribed circuit is zero by
Kirchhoff at the contracted vertex, so these demands are the differences
of consecutive labels around that circuit, uniquely given its starting
label. Use the four palette elements to index the basis of F₂⁴. A prescribed
edge with label x is included in coordinate x. The induced boundary at a
leaf is the XOR of its two prescribed edge basis vectors; it is zero at u
and at nonleaves. All these boundaries are even-weight vectors and their
total XOR is zero because each prescribed edge has two endpoints.

On the pruned tree T−u, assign to each edge the XOR of those boundaries on
one shore of its cut. This is the unique tree solution for vanishing
coordinate boundaries in G−e*. The linear map sending the four basis
vectors to their respective palette elements maps each tree vector to q(e),
by Kirchhoff and uniqueness of tree flows with those boundary demands.
It maps both zero and the full four-label vector to zero. Hence the even
tree vector on every present edge has weight exactly two. Combining the
four lifted even subgraphs with S gives exact multiplicity two on G−e*.
Every connected edge component of a lifted even subgraph is a simple
circuit because G has maximum degree three.

At u the two prescribed incident edges have the same label x. If w lies
in its x-colored circuit D, the two u–w arcs of D combined separately
with e* give simple circuits. They use every edge of D once and e* twice.
Split the old x-colored class into at most two classes, leaving its
other disjoint circuits in one of them. The resulting cover has at most
six even classes and still contains each prescribed circuit unchanged.
If u and w are only colored alike but are in disjoint circuits, combining
these circuits with two traversals of e* is merely a closed walk.

### Near prior work and scope

The non-defect 4-flow lifting benchmark is Theorem 3.1 of
[Hoffmann–Ostenhof, C.-Q. Zhang and Z. Zhang](https://arxiv.org/abs/1711.10614).
The ordinary one-edge-short 4-flow relationship has significant prior
work, including [Zhang 1996](https://math.wvu.edu/~cqzhang/Publication-files/my-paper/DM-1996-5CDC.pdf).
The point tested here is the exact same-component requirement for this
specific lift with prescribed circuits, and the positive/negative
gauge controls. No historical priority or unrestricted theorem is claimed.

### Literal 22-vertex controls

The interactive Gemini 4 Neon xhigh peer supplied the candidate and literal
cover for a public problem statement. The independent checker verifies all
of the following rather than accepting the model output:
- 22 vertices, simple cubic, 33 edges, 3-edge-connected, four prescribed
  triangles and spanning tree complement;
- 11 distinct-member simple circuit sequences with each graph edge appearing
  exactly twice, including the four prescribed triangles;
- zero nowhere-zero F₂² flows on the contracted graph, zero after one
  named bad deletion, and 18 after the named good deletion;
- for the specified literal flow on the good deletion and all 256 gauges:
  96 endpoints on one color circuit, 32 aligned but on separate circuits,
  and 128 unaligned. The two named gauges give the claimed opposed outcomes.

The colored lift is checked using a tree boundary XOR, while the quotient
flow counts are checked separately by choosing every nonzero cotree
assignment and using unique spanning-tree completion. These witnesses
test the method, not the prescribed-cycle conjecture: a separate ordinary
cover can also lift through triangle expansions in this literal example.

```sh
python3 check.py | diff -u LITERAL.log -
lean LiteralCover.lean | diff -u LITERAL.LEAN.log -
```

Lean verifies only the positive literal 11-circuit witness, without axioms.
The flow census and gauge classification are replayable Python, and the
general conditional lifting argument is written, not fully formalized.

### A separate all-deletions obstruction

The [42-vertex witness](obstruction/README.md) has a prescribed CDC but
the intact quotient and **every one of its 22 single leaf-edge deletions**
lack a nowhere-zero 4-flow. A Petersen projection proves all failures
structurally; a separate exact tree dynamic program checks them literally.
Lean verifies its positive 21-circuit cover as well. This defeats using
the defect-one method without preprocessing, but not reduction-aware
versions: the graph does have cyclic 3-edge cuts. It is not a
counterexample to prescribed CDC or a resolution of Problem 5.1.
