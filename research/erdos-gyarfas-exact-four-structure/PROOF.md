# Structural restrictions on four-length half-size two-poles

Let G be a finite simple minimum-order counterexample to Erdős–Gyárfás
of order N, and let H be **any** connected simple dyadic-free graph
of order n with 2n≤N, two marked portals s,t of degree two and all
other degrees at least three. There is no assumption that H is an
induced subgraph of G or that its vertices come from G. Let S be its
actual simple terminal path-length spectrum, and D={4,8,16,…}.

## Scope of the previous four-length minimum

The exact weighted-route proof of |S|≥4, as reported in
[PR #233](https://github.com/derekblair/math-proofs/pull/233),
applies in this broader setting. Inspect its ingredients:
every fusion, cap, concatenation or one-defect doubling is a fresh
simple graph of minimum degree≥3 of order <N; its cycles either
come from H or must realize the typed terminal lengths. The
block-cut chain uses the same fresh smaller repairs on individual
blocks. The route stabbing, contact bound, and weighted cover use
only H itself. The absolute order bound obtained *elsewhere* by
pruning vertices from the original host is not used in this proof,
so there is no literal/induced-in-G assumption. This applies to
every nonbridge block in the block chain too, giving |S|≥7 when H
is articulated. In particular an exact-four H is biconnected.
The portal identification result from the previous proof is also
scope-free: S∩D≠∅, including adjacent and common-neighbor portals,
because any fold deficit is repaired by a fresh double of order
2n−3<N.

## 1. Portal adjacency is impossible when |S|=4

Suppose st is an edge. Each portal has exactly one other neighbor;
write u for the other neighbor of s and v for that of t. If u=v,
deleting that neighbor separates the portal triangle from the rest;
the bare triangle violates degree≥3 at its nonportal. Thus u≠v.
Moreover Q=H−{s,t} is connected: if it had more than one component,
each must attach to both s and t by biconnectivity, but each has
only one surviving attachment edge. In Q only u,v lose one degree
and thus have degree at least two. If either exceeds degree two
there, Q has at most one defect, so take it as is or double at
that unique degree-two vertex at order ≤2n−1<N; contradiction.
Both have degree exactly two. Thus Q itself is a connected half-size
two-pole and has at least four actual u–v path lengths. Every old
simple terminal path other than st is exactly such a path plus its
two attachment edges, hence
                       S={1} ⊔ (S_Q+2).
This gives |S|≥5, excluding all exact-four adjacent poles.

## 2. H−{s,t} remains connected

Now suppose s,t are nonadjacent. Every component of H−{s,t} must
attach to both s and t by biconnectivity. If disconnected there
are exactly two components, each attached by exactly one edge
to each portal. An attachment inside one component cannot be
repeated: deletion of the common neighbor would separate the
other vertices, and a singleton common neighbor has degree two
despite being a nonportal. If an inside attachment has degree≥3
after deleting s,t, the component has at most one degree-two
defect and the direct or doubled smaller repair contradicts
minimality. Thus both components are connected half-size
two-poles. In each, the full set of simple paths from s to t
via only that component has at least four lengths, adding two
edges to its internal spectrum. Since |S|=4, each of these two
shifted sets equals S. Select a length d in S∩D, then choose
one path of length d in each separate branch. Their internal
vertices are disjoint, so they make an old simple cycle of
length 2d∈D, contradiction.

## 3. At most one two-contact component off a longest route

Fix a longest actual s–t path P of length L. Let Q be a connected
component of H−V(P) whose entire P neighbor set is exactly
{a,b}. Write r_a,r_b for its boundary edge counts to those
two distinct contacts. Use Q together with a,b and all its
boundary edges, omitting the optional P chord/edge ab for
the moment. Every vertex in Q has degree at least three in
this subgraph. If r_a≥3 and r_b≥2, there is at most one
defect at b. If r_a≥3 and r_b=1, instead omit b completely;
only its unique inside neighbor can lose one degree, never
dropping below two. Both cases give a smaller graph either
directly or after doubling at a sole defect, at order ≤2n−1<N.
Thus r_a,r_b≤2. Consider the three remaining types.

* (2,2): ab cannot exist, as adding it gives minimum degree≥3
  on Q+a+b, a smaller graph. The induced Q+a+b is a genuine
  half-size two-pole with portals a,b. All its a–b paths are
  actual ears in H.
* (2,1): ab would give at most one defect on Q+a+b and thus
  the same smaller contradiction, so is absent. Omit b;
  let x∈Q be its inside endpoint. In Q+a, a has degree two
  and x can lose just one degree. If x retains degree≥3,
  a is the sole defect and doubling contradicts minimality.
  Thus Q+a is a half-size two-pole with portals a,x and each
  of its terminal paths lifts to a genuine ear by the edge xb.
* (1,1): Q itself is a half-size two-pole with two distinct
  inside attachment endpoints. If they coincide, their
  common vertex separates the rest, or the component is a
  forbidden degree-two singleton. The exact inside degrees
  follow by the sole-defect repair. Add the two boundary
  edges to its terminal paths.

In each case at least four lengths occur as actual Q ears
between a,b. Replacing the interval [a,b] along P gives a
translate of these four lengths contained in S. Since
|S|=4, this translated set is all of S. In particular Q
can realize the full deficit set {L−u:u∈S}, including
a neutral (deficit-zero) ear. Independently it also has
a **power ear** from the arbitrary-degree cap (length two
if an inside endpoint is repeated; otherwise cap all distinct
ports, or the two-port midpoint repair). This ear has positive
deficit: lengthening contradicts longest P, and neutrality
would give a forbidden dyadic cycle of twice its length.

Suppose there are two such components. Their ear interiors
are disjoint. If their two intervals are nested, allowing
equal intervals or one shared endpoint, choose an outer
power ear and give the inner ear the same deficit (available
by saturation). The two ears and leftover outer path arcs
then form a simple cycle of twice the outer power length, in
D. If the intervals strictly interlace, choose both neutral
ears. The crossing/backtracking route is longer by twice
the positive overlap, impossible. If intervals are disjoint
or touch, replacing both is independent, with a shared endpoint
of two touching intervals visited just once. The sumset from
two full four-length profiles gives at least 4+4−1=7 distinct
terminal path lengths after translation, contradiction.
These cases exhaust relative intervals, so at most **one**
off-path component can have only two distinct P contacts,
regardless of its number of boundary edges. Every other
outside component has at least three distinct P contacts.

This excludes the adjacent chamber and constrains the other
exact-four chambers, but neither proves |S|≥5 in general nor
resolves Erdős–Gyárfás. All results are all-order structural
statements; the finite controls below test their main path
and graph interfaces, not a global census or Lean proof.
