# All-geometric 13-shore polar partitions
The graph is orthogonality on the 117 vectors normalized first nonzero coordinate 1 with B(v,v)=2 over F3, with B the polar form of Q=x0x1+x2x3+x4x5. Brouwer–Van Maldeghem, [Strongly Regular Graphs §10.35](https://homepages.cwi.nl/~aeb/math/srg/rk3/srgw.pdf), already state two maximum coclique orbits, one of form C(U) for totally singular projective lines U, and give a known 13-shore partition by lines of one totally singular plane. We independently regenerate the orbits and classify the partitions whose shores are all of C(U) type, not those involving any nongeometric shore.

Increasing-index DFS generates every size-nine independent set exactly once by intersecting allowed nonneighbor sets until nine have been included. The formula x−2 B(x,r)/B(r,r) r for nonisotropic r preserves B by expansion. Select every twelfth normalized reflection in the definite projective index order and form exact orbit closures. The 6,760 cocliques form orbits of 520 and 6,240. The first type has exactly four common orthogonal singular points, which are pairwise orthogonal, spanning the recoverable totally singular projective line U. Conversely the nonsingular vertices perpendicular to all four recover the given coclique. This agrees with the primary monograph's orbit classification.

For the 520 geometric cocliques, fix one and enumerate all exact covers by nine-sets containing it. At every stage branch on every viable coclique at a mandatory uncovered vertex; filtering by previous disjointness is exact. There are 3,070 covers through the anchor, hence 3,070·520/13=122,800 unordered geometric partitions by double count and transitivity. The exact chosen-reflection closures on partitions cover all these because every partition can be mapped to one containing the anchor, and the explicit closures are disjoint. Seven chosen-reflection orbits suffice; no claim that they are distinct under all abstract automorphisms is needed.

Each tangent reconstruction requires 13 distinct four-shore omission masks (the lines of the distinguished PG(2,3)), each complementary nine-shore support admitting nine disjoint transversal nine-cocliques. For each possible mask generate every transversal coclique using pairwise nonadjacency and test exact cover by branching at an uncovered vertex. This is necessary only; simultaneous compatibility also forbids any repeated pair across mask groups.

Deterministic representative order, sizes, anchored counts, and feasible omissions:
* 4160 / 104 / 4
* 3120 / 78 / 4
* 80 / 2 / 13
* 37440 / 936 / 1
* 37440 / 936 / 1
* 3120 / 78 / 1
* 37440 / 936 / 0

The 80-orbit representative's 13 singular lines have union of thirteen pairwise orthogonal singular projective points, so these are the lines of one totally singular 3-dimensional space, i.e. singular-plane type. Combined with the separate parent simultaneous-mask LRAT proof for that partition, this rules out all-geometric polar partitions for the tangent reconstruction. This replay proves only the exact census/individual masks; it does not contain or replace the independent plane LRAT proof.

Run bash verify.sh, then diff its combined output with VERIFY.log. Python 3 and GNU C++17 unsigned 128-bit required. The optional complement_cover.py generates an edge-exact-cover SAT formula for the stronger all-polar question; recording its construction is not a claim of UNSAT.
