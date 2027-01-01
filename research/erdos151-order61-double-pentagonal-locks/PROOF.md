# The double pentagonal anti-pool forces three outside lock witnesses

In the pinned order-61 maximum-ambient-degree-12, no-free-13 setting of
PR #179, let a core edge bv have ambient codegree six and let both
core anti-pools have size five. Then in every good coloring obtained
after removing both endpoint stars, the following conditions are necessary.

* Each pentagonal anti-pool has two nonadjacent old cycle edges of the
  same minority color and three edges of the other color; the minority
  color agrees between the two cycles.
* The five core-common positions attach by a matching on each side.
  The attachment edges have equal colors across sides at all five
  positions. The minority position attaches to each cycle's unique
  vertex not incident to a minority cycle edge.
* All ten cycle edges and all ten attachment edges are locked by twenty
  distinct old triangles. Every third vertex of such a triangle lies
  outside both closed ambient anchor neighborhoods. At least three
  distinct outside vertices are used.

The pinned order-61 ambient-codegree-six lemma already proves that
each pool is C5, both endpoints have F-degree eleven, and core codegree
is five. Each common set on the F-side therefore equals the set of five
common core vertices, and each attachment is a perfect matching. The
ten wings have F-degree eight and ambient wing codegree three, hence
satisfy tight R47 equalities. No cross anti edge is possible: pick any
independent local anti pair containing the given wing, and an independent
opposite pair omitting the putative opposite neighbor (every pentagon
vertex can be omitted). A further deleted neighbor would violate the
tight-wing degree bound. The same argument omits the ambient-only
opposite anti vertices. Both center stars are removed.

Fix the five common labels in left cycle order and independently fix
right cycle order. Their relative matching is a permutation. For any
old cycle coloring and bv color t, enumerate all admissible wing
assignments on each side. A common position is an active cross
constraint precisely when both old attachment colors equal 1-t. A
wing pair fails at that position precisely when both its wing colors
also equal 1-t: the outside triangles then force the two star spokes
to t, making the central triangle monochromatic. This follows by
testing both values of each spoke; choices are independent across
the five positions. A mask of active positions makes color t
impossible iff it meets every bad-position mask of admissible wing
pairs. The two active masks are disjoint, and where neither is active
the attachment colors differ. Swapping the sides permits sorting the
two integer edge color words. There are 32*33/2 times 5! = 63,360
systems. The attached audit checks every pair of disjoint rejecting
masks, obtaining 60. In all 60 the masks are complementary, the
cycles have the same minority color, and the mask of that attachment
color is the singleton pairing the two unique vertices missing
minority cycle edges. The checker also directly enumerates wing pairs
and all four spoke assignments per position on each failure and all
twenty single-edge flips, without using the active-mask criterion for
that latter check.

The minimal core excludes successful extension. Hence every good old
coloring has the failure signature. Flipping any of the twenty old
edges would permit extension, so such a flip is not an old good
coloring. It must create a monochromatic old triangle. Its two other
edges have the color opposite to the original color of the locked
edge. For an old cycle edge, the witness cannot be in its own anchor
neighborhood (it would form an ambient K4 with that anchor).
For an attachment edge, the same K4 argument applies since both
endpoints are in the local anchor neighborhood. On the opposite
side, any possible witness in the opposite anchor neighborhood is
either common (already excluded by the same K4 argument), the
opposite anchor (not adjacent to this edge's wing), or an opposite
anti vertex (no cross wing-to-anti edges, as proved above). Thus
the third vertex lies outside both neighborhoods. No two locked
edges can share their witness triangle, since the third vertex lies
outside and all lock edge endpoints lie inside the union.

Every wing sees at least one locked edge of each color: the pairwise
disjoint minority cycle edges and three majority cycle edges cover
all majority incidences, and the only missing minority vertices
have minority attachments. If at most two outside witnesses served
all locks, then each wing would be adjacent to both witnesses, with
opposite incident witness colors. Set each wing's majority-lock
witness to the one having opposite-to-majority color at that wing.
A majority edge between two wings forces the same choice at both
ends; a minority edge forces the same choice too, since the minority
witness is the other of the two. Each cycle is connected, so the
choice is constant along each side. If both sides choose the same
majority witness, it has all ten wing neighbors and all four majority
common neighbors, degree at least fourteen. If the sides choose
opposite majority witnesses, each witness must see all ten wings and
all five common positions: one side uses it for the four majority
positions, and the other for the one minority position. Either case
violates ambient maximum degree twelve. Therefore at least three
third vertices are needed.

Run `python3 audit.py | diff -u AUDIT.log -`. This is a necessary
structural reduction for the double-pentagonal subcase, not the
exclusion of that subcase, a graph counterexample, or a Lean result.
