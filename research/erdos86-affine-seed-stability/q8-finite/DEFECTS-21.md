# Strengthening the defect requirement to 21

Any 683-edge square-free subgraph of Q8 has at least **21 even
squares**. This is still a restriction on the outstanding 683-edge
case, not a determination of the extremal number. It strengthens the
[17-defect result](DEFECTS.md) by excluding weights 17 and 19. The
weight must be odd: modulo two, the number of odd squares is the edge
count since every edge lies in seven squares, and the total number of
squares (1,792) is even.

## Two additional inputs

**The nearly full parity side.** In Section 6 of
[Minamoto, arXiv:2603.29127v5](https://arxiv.org/html/2603.29127v5#S6),
each parity side of any 682-edge odd-square graph has at most one
degree-four vertex. Here is the short version using Minamoto's
field identity. On either parity side, let h=2d-8. Then
sum h=340 and sum h^2=1024. The second identity follows directly:
make the signed adjacency T with retained edges +1 and missing
edges -1. Then T^2=8I, since the two length-two walks between any
distance-two vertices have opposite products by odd-square parity.
Apply T to the all-ones vector on the *other* parity side. The same
argument with sum h variable also gives the 682 ceiling: the
nonnegative polynomial sum is 2048-6*sum h, and sum h is even.
At the ceiling, the nonnegative even-field polynomial
(h-2)(h-4) has sum 1024-6*340+8*128=8, and at degree four it
contributes eight. Thus there cannot be two such vertices on one side.

Consequently no 683-edge square-free graph is obtained by deleting one
edge and adding two to a 682-edge odd-square graph. Each missing
addition must have a blocker by minimum degree four, and it can have
at most one blocker because the deleted edge and the addition lie
together in at most one square. Its two endpoints then have degree
four, by the radial-square count in the 17-defect note. There is at
most one possible addition between the two permitted degree-four
vertices. A three-toggle repair to an odd-square graph would give
either this situation or three pure additions to a 680-edge odd-square
graph (excluded in the 17-defect note).

**Small cuts in Q7.** A cut of size at most 9 is either empty or a
singleton vertex star. For completeness, the induced edge bound
e(T) <= |T| log2(|T|)/2 follows by induction on dimension. When
splitting into layers of sizes a <= b, add at most a edges
between layers; the induction closes by binary entropy concavity,
H_2(a/(a+b)) >= 2a/(a+b). Thus a cut with smaller shore size
s in [2,64] has size at least s(7-log2(s)) >= 12, by concavity
on that interval. The s=1 cut has size seven.

## Classification and repair at weights 17 and 19

Use the square-cocycle notation of the 17-defect note. In Q7, a
nonzero cocycle of weight at most 12 is one of:

| Weight | Possible edge repair |
|---:|:---|
| 6 | One edge. |
| 10 | Two edges. |
| 12 | Two or three edges. |

To verify the table, when all chosen squares share a vertex use the
direction cut k(7-k). Otherwise split Q7 along a coordinate with
both facet restrictions nonzero. In Q6 the minimum is five and the
next possible nonzero weight is at least eight by the common-vertex
argument. Under the weight-12 budget both restrictions must therefore
be five, each an edge star. The crossing cochain Z differs from the
sum of their two edge repairs by a Q6 cut, as in the 17-defect note.
Its size is at most two, so this cut has at most four edges and must
be empty by the Q6 minimum cut six. Thus |Z| is zero or two and the
two original facet edges repair the entire cocycle.

A Q8 cocycle of weight w=17 or 19 cannot have a shared vertex (the
direction-cut weights are 0,7,12,15,16). Choose a coordinate with
both restrictions nonzero, sorted as H0,H1 by weight. They are at
least six, and each is six or at least ten, so at least one is six.
If a facet has weight above 12, the only possible pair is (6,13) at
w=19 with no crossing squares, impossible since the restrictions
would have to be identical. Let A and B be edge repairs of H0 and H1
in the common Q7 coordinates. With V the crossing edge cochain,
V + A + B is a Q7 cut. An empty cut means repair by the facet edges;
a singleton cut means adding the one vertical edge at its
distinguished vertex to the facet repairs.

- **(6,6):** |V| is five or seven. The cut has at most |V|+2 <= 9
  edges. Hence there is a repair with at most three edges.
- **(6,10):** |V| is one or three. The cut has at most 6 edges and
  is empty, so the repair uses three edges.
- **(6,12):** possible only at w=19, with |V|=1. If B uses two
  edges, the cut has at most four edges and the repair uses
  three edges. If B uses three edges, the putative cut has at most
  five edges and would be empty, but V + A + B has odd cardinality
  modulo two. This branch is impossible.

Every repair has odd size, since each toggled edge changes seven
square parities and w is odd. The cases reduce to a one- or
three-toggle repair, excluded above. No claim about weight 21
or larger, Lean formalization, or the global Erdős problem follows.
