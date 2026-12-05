# Balanced return certificates can require superpolynomial integer usage

This is a general obstruction to extending the unit-certificate proof
in [the four-label threshold](FOUR-LABEL-RETURNS.md) to every infeasible
serial exchange schedule. It applies inside the temporal reduction of
[Cao–Qi–Wang Question 11.2](https://arxiv.org/html/2611.34013v1#S11).
It proves neither a width lower bound nor a running-time lower bound.

For each m≥1 there is a schedule on k=3m²+5m+4 labels with 2m+2
layers. It has a balanced nonzero return packing, but in **every
integer** balanced nonzero return packing the last layer's switches
each have aggregate usage at least 2^m. Thus unit packings do not always
exist, and no polynomial bound in k on that integer usage can hold.
This is 2^{Ω(√k)} along the family. Normalized rational packings may
still have short bit encodings.

## An oriented circulation amplifier

Write [W] for the signed edge-incidence vector of an oriented cycle W.
In a K4 with hub 0 take:

    A: 0→1→2→3→0
    B: 0→2→3→1→0
    C: 0→3→1→2→0
    T: 1→2→3→1

Then [A]+[B]+[C]=2[T]: the spokes cancel and each directed triangle
edge is used twice. Subdivide edge 3–1 once, preserving the relation
on signed edge vectors. Now A and T are both four-edge cycles, and T
has neither diagonal. This is the first module.

For each following module identify its A, preserving its orientation,
with the preceding T. This adds only the chord 0–2 and the two edges of
a fresh length-two chord 3–u–1. The fresh T is again chordless at creation:
its 1–3 diagonal is absent because it was a diagonal of the previous T
and is now subdivided; 2–u is absent because u is fresh. Consequently the
new 0–2 and both edges of 3–u–1 are genuinely new.

Use A_1, B_i and C_i for every 1≤i≤m, and the reverse of T_m as
the active layers, in that order. The signed vectors have exactly one
dependence up to scalar, with coefficients

    A_1: 1
    B_i,C_i: 2^(i−1) each
    reverse T_m: 2^m.

For uniqueness eliminate the last module. Its new 0–2 edge forces
equal B_m and C_m coefficients b. Its new 3–u–1 path forces the
reverse-T_m coefficient to be 2b. These three terms combine to
−b[A_m]=−b[T_(m−1)], so repeat the argument in the previous module.
At the base the same two edges give equality of B_1,C_1 and a
reverse-T_1 coefficient twice that value; the remaining term on A_1
then has the same coefficient as B_1 and C_1. The positive relation
is the sum of the module identities with weights 1,2,4 and so on.

## From circulation to the exact certificate ray

Subdivide all edges of the glued graph to paths of length m+1 and
lift each layer cycle along those paths. Before this last subdivision
the graph has m+4 vertices and 3m+4 edges. Afterwards it has
k=3m²+5m+4 labels. It is simple, and its undirected girth is at
least 3(m+1)>2m+2. Every temporal return moves at most once per
layer, so its closed walk has length below that girth. Such a walk
has zero signed incidence on each edge: after canceling opposite
traversals, any nonempty directed circulation contains a directed
simple cycle, which would be too short.

A balanced return packing must therefore have a zero total signed
incidence. Since its switch usage is constant on every layer, its
layer usage vector is a multiple of the unique dependence above.
For an integer packing the first layer usage is a positive integer,
hence the last usage is at least 2^m. Conversely the primitive
dependence gives an integer packing. On every physical edge, pair its
uses in one direction with its equal-weight uses in the other. Opposite
occurrences belong to distinct layers, since a layer is an oriented
simple cycle. Each paired use is a valid two-switch temporal return,
starting at the earlier occurrence's tail and using waits as needed.
Thus the lower bound is sharp on the family.

There is also a small case without any subdivisions: on four labels
use layers A,C,B,reverse T from the displayed K4. Of the nonempty
returns, there are nine two-switch returns, no three-switch returns,
and exactly two four-switch returns (1→2→0→2→1 and
3→0→3→1→3). All have zero signed incidence. The same equation
forces usage (1,1,1,2) up to scale. This does not contradict the
previous seven-layer theorem: these are different schedules.

Run `python multiplicity.py`. Standard-library replay exhausts all
returns in the four-label case and checks exact rank, subdivision
sizes and compressed two-switch pairing for m up to 32
(3,236 labels, terminal usage 4,294,967,296). No end-to-end Lean
claim. The next step is to look for arguments that use a compressed
rational flow, rather than a bounded number of copies of each layer.
