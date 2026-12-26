# Seven fixed matching colors: different two-triangle moved supports

In a K12 one-factorization derived from the unsigned elation
semibiplane model of an order-12 plane, consider a local
fixed-point-free involution fixing exactly seven of the eleven
matching colors. The four moved colors form two conjugate pairs.
This packet excludes the complete subclass in which each pair projects
onto two triangles on the six collapsed vertex blocks, with the two
projected supports distinct. Neither any other surviving support
shape nor order-12 plane existence is decided here.

## Exact support and residual skeletons

Each moved matching projects onto a simple spanning 2-factor. A
transposition edge, or two physical edges on the same block pair,
would cause overlap with its conjugate. On a collapsed edge used by
both supports their two alignments must be complementary. The
preceding support reduction excludes an identical pair of
two-triangle supports (complementing the three edges of a common
triangle reverses its required parity). For two distinct partitions
of six positions into two triples, the unordered pair is unique up
to permutation: the common 2x2 contingency table has entries
(2,1;1,2), up to changing component order. Its stabilizer has order
16 and can interchange the supports. We take the exact masks 5905
and 6354 in lexicographic edge order.

Residual edge capacity for invariant colors is two minus the number
of moved supports using that edge. A fixed color consists of loop
blocks and a matching of the remaining blocks. The loop partitions
are (6), (4,2), or (2,2,2). To exhaust the residual stage, the
primary adds nondecreasing loop-free matchings one at a time;
the independent loop-free filling directly iterates the
multiplicity of each of the ten allowed matchings. Both enumerate
exactly 268 labeled fillings and 37 support-normalized skeletons
(2, 8, and 27 in the three respective loop profiles).

## The two relative phases and literal normalization

For the chosen orientation of each projected cycle, write t(v)
for the bit of the endpoint used by one moved color on its outgoing
arc. At v the incoming arc uses the other bit. The alignment on
u→v is t(u)+t(v)+1 mod 2. Each triangle imposes an odd alignment
XOR, and each of the two-triangle supports retains a relative
starting bit between its two component roots. The two relative
bits are separate, because the color names within each moved
pair are unordered independently.

The four parity equations are independent: a dependence would
identify a union of whole cycles from the two sides, which would
require a shared triangle or identical supports. The 15 alignment
bits and two phases modulo the five-dimensional star cut gauge thus
give 2^8=256 normalized assignments before duplicate matching
exchanges. The common flip is invisible; a cut trivial on the
support union is constant because that union is connected.
Duplicate invariant colors act on matching masks entirely outside
the support union. Each is an independent toggle after gauging,
since a sum of these masks cannot be a nonzero cut vanishing on
the connected support union. Each row explicitly satisfies the
capacity constraints.

The primary acts abstractly on alignment positions, toggling common
edges when the supports are exchanged. For each target component
root it pulls back to the source vertex and complements its outgoing
bit if the orientation is reversed. The XOR of the two transported
root bits is the new relative phase. The alternate instead
physically expands all twelve endpoints, permutes them, extracts
the two moved-color orbits and their relative phases directly, and
normalizes in a different star gauge with root 2 rather than 0.
An additional pointwise control checks the abstract and literal
maps on every root-0 gauge state and every relevant relabeling.
Finally an independent raw edge checker verifies every submitted
row is a literal K12 factorization and its four moved colors contract
to precisely these supports.

The full orbit histograms agree. A nonfree mark lifts to an
automorphism outside the common flip; it is excluded by the previous
local bound |Aut|<=2. The free cohort contains 20, 708 and 2,392
cases in the three loop profiles, totaling 3,120.

## Rooted exclusion

The unsigned elation semibiplane model is described in
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
At a deleted vertex the other eleven vertices' edge set partitions
into five rainbow 2-factors. Factors from distinct deleted classes
share one or two outside edges, according to whether their root
anchors are equal. Thus every row and column of a compatible
overlap matrix permutes (1,2,2,2). Forgetting the actual anchor
labels is a relaxation. The two circuits enumerate exact domains
with independently implemented matching and cover branches, using
opposite deletion orders and direct versus translated partner
domains. Translation needs only the factorization involution, not
an extension to any plane.

Both circuits reject all 3,120 free representatives by exhausted exact zero-pair joins. There are no empty-domain first rejections, no fallbacks, and no residual.

Run `sh replay.sh` with Python 3 and C++17. No new Lean result,
publication priority, full f=7 exclusion or plane claim.
