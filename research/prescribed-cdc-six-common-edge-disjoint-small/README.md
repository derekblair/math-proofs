# Common edge with disjoint exterior supports, all of sizes at most four

Consider a robust six-mark no-flow tree and a common edge of the six
Steiner subtrees. At both endpoints, the two exterior supports partition
the six labels, and each of these four proper supports has size at most
four. We show this restricted case cannot occur. Both endpoints are
leaves of the common intersection, because another incident common
edge would require its away arm to contain all six labels. The
intersection is connected, so it is exactly the chosen edge.

Up to swapping exterior arms, the two partitions have types 2+4 or
3+3. If the two unordered partitions agree, cutting one appropriate
exterior stem on each side separates that mark side globally in two
edges while leaving the common edge uncut. This contradicts
robustness. All remaining possibilities under a common S6 relabeling
are the following mask pairs, with labels indexed 0 through 5:

- (3,5) and (3,12): two 2+4 partitions, distinguished by intersection
  size one or zero of their 2-sets.
- (3,13) and (3,7): a 2+4 and a 3+3 partition. Intersection size one
  stands alone; intersection size zero is exchanged with two by
  complementing the 3-set.
- (7,11): two unequal 3+3 partitions. Intersections one and two are
  exchanged by complementing one 3-set.

For each exterior arm the support size is two, three, or four (there
are no mono-arms here). The earlier exact rooted four-mark certificate
covers all their relative orientations and cut costs, since a
full/pure-pair-period profile in an actual obstruction would already
give a flow by merging a pair and applying the established
unconstrained-relative five-mark theorem. We place the active labels
into every literal local order, remove pure-pair-period profiles by
explicit translation, and coalesce only paired upper cut values on
identical oriented color profiles. There are 3, 58, and 9,011 literal
color profiles for support sizes two, three, and four respectively.

For each endpoint construct its entire physical profile. Normalize the
common stem to A=1; the two exterior roots then have stems 2 and 3.
Apply the corresponding palette rotations to their local profiles,
take every product across the disjoint supports, and also take the
global palette involution swapping 2 and 3. The sixth load is forced
by XOR conservation, so only 1024 normalized points are needed. For
each terminal cut, compute both clipped endpoint cut orientations
using the fork min-plus rule. Gluing across the common stem requires
that the sum for each orientation reaches four. It is sufficient for
this scan to test the six singleton cuts first, because all
cut-eligible pairs already match in color.

The exact census tests 1,654,760,698 literal endpoint pairs. Only
7,572,421 pass the necessary singleton-cut envelope gate, and all have
a matching load profile. The independent Python implementation
compares 810 literal endpoint profiles and all 31 paired cuts with
the packed C++ construction. This is the complete disjoint
small-exterior scope, not the one/two five-support cases, overlapping
exterior arms, a larger intersection, or the full six-mark problem.

Run `bash replay.sh` with the adjacent published four-mark certificate
source shards, or pass the exact joined certificate file. Both the
generator and the finite C++ check are source-only. No large generated
table or executable is committed. The terminal scan is not written
in Lean; it uses the previously verified four-mark rooted certificate
and separately proved cut and palette identities.
