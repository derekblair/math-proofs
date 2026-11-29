# Partial reductions for a nonsplit 9+18 Tomar omitted graph

This packet treats abstract Kirkman triple systems of order 27 and individual compatible auxiliary resolutions with different omitted four-role sets meeting in one role. It is independent of the ambient 40-point design bounds. It does not classify all 9+18 graphs or solve the order-12 plane problem.

## A general directed reduction: at most 36 candidate additional 9+18 masks

A held 9+18 graph has a small component U that is a closed STS(9). Its omitted blocks partition into four roles. Every retained triple meets U in exactly one point (Tomar, Lemma 7.4). Writing V for the other 18 points, the retained triples give a simple 9-regular graph H on V, with the larger endpoints joined and its small endpoint as edge label. The nine small endpoint labels form a one-factorization of H: the unique triple on any pair (small point, big point) gives one incident edge. The nine retained roles and the nine held auxiliary classes form two further mutually orthogonal one-factorizations. Equivalently the three labels small-point, role, held-tag give a Latin square, whose 81 cells are each in two of the 18 transversals indexed by big vertices. Each such transversal pair meets in at most one cell.

Suppose another omitted graph on the same base resolution is also 9+18 and has small component U'. Different omitted masks cannot have the same component, since its internal triples use exactly the four omitted roles.

The two small components cannot be disjoint. Otherwise each pair with one point in each component has its third point in the remaining nine points: there can be no pair wholly inside either component in this crossing triple. A fixed point in either component has all nine other-component neighbors, giving nine distinct third points in the remainder. Thus all cross-component pairs among the three groups are covered, and each group is closed. Relative to U all 81 crossing triples are then the entire retained system, forcing the originally held graph to be 3K9, a contradiction.

Their nonempty intersection has exactly three points. For any common point, its triple in the common omitted role lies in both, giving at least three points. A proper closed subset of an STS(9) has at most four points (the triples from one point outside the subset give distinct other outside points), and it cannot have size four because its triples give degree (4−1)/2. The intersection is thus one triple A of the common role. The six points in U' outside U are the union of two triples B,C of that same role: it partitions U', and its other two triples are disjoint from A. Every pair between B and C completes to one of the three points of A, since no such triple can contain another point from B or C by linearity. Thus H[B union C] is K3,3, and their small labels are just A. All nine such edges must be in the three cross roles omitted by the new mask, three per role, and this determines that mask. A raw candidate can be checked by scanning the K3,3s, role identities and counts, then applying the remaining connectivity and auxiliary checks.

For a fixed common role and one fixed small triple A in it, eligible pairs of its six big triples are disjoint as pairs of blocks. A fixed small-point label x in A gives a perfect matching on the big shore; if eligible pairs B,C and B,D existed, every vertex of B would have its x-partner in both C and D, impossible. This gives at most three block pairs per A, three choices A per common role, and four common roles: at most 36 masks before incidence pruning or auxiliary checks.

## Explicit nonbipartite 9+18 fixtures and crossing-chart exclusions

Use F9 = F3[i] with i² = −1 and represent a+bi by a+3b. Start with the Latin square indexed by x and r, entry x+r. For fixed distinct affine slopes a,b not equal to 0 or −1, the nine transversals r=ax+u and the nine transversals r=bx+v form two orthogonal mates. Before any switch, their intersection graph is K9,9. For the three slope pairs in this packet, the ratio multipliers a/b and (1+a)/(1+b) generate a subgroup with orbit {1,−1,i,−i}. On that orbit exchange the r=ax and r=bx transversal memberships. This maintains exactly one incidence in each row, column and symbol at both transversals (the orbit is invariant under the two ratio multipliers) and keeps all pair intersections at most one. The intersection graph now contains a triangle, hence is nonbipartite. Its complement consists of two K8s and the two switched vertices, each with four neighbors in each K8 of the complement.

An explicit triangle-factorization of that complement is obtained by taking an affine STS(9) on each K8 plus a placeholder, assigning the four complementary two-point pairs of lines through the placeholder to the actual four neighbors of each switched vertex, and replacing the placeholder by whichever switched vertex belongs on that pair. Align the four factors so each global factor uses both special vertices once. Together with any small affine STS(9) and the switched crossing chart, this gives the literal 27-point fixtures generated in construct.py. The fixture checks the full STS pair coverage, all base parallel classes, the held orthogonal resolution, both exact omitted components, and nonbipartiteness.

For these three fixed crossing charts, exclusion.py shows there is **no** second auxiliary compatible with the held one, regardless of how its omitted small and large triangles are resolved. The search is a relaxation: an added auxiliary has six crossing triples per class, of six fixed crossing roles and all different held tags. The six crossing triples use distinct points, leaving three uncovered small points and six uncovered big points. The latter six must partition into two triangles of the complement of H. Allow *every* such partition, whether or not its triangles are in any one global triangle factorization, and ignore the small leftovers entirely. Exact-cover the 54 retained crossing triples with nine such packets. Across these packets the retained internal large triangles may not repeat an edge (Steiner linearity). The algorithm checks every admissible crossing six-role mask with this necessary condition.

In the first two charts no mask can even cover all 54 crossing triples in the unconstrained packet union. For the third chart precisely four masks survive this first test, and none permits even an exact crossing cover whose selected internal large triangles do not reuse a pair. Therefore no step depends on which internal completion is chosen. All three are real 9+18 examples, not a universal exclusion of this type.

## Replay

    python3 slopes.py
    for a in '6 3' '7 4' '8 5'; do
      set -- $a
      python3 construct.py "$@" "D$1-$2.json"
      python3 exclusion.py "D$1-$2.json"
    done

Primary source for the 9+18 component and crossing structure: T. S. Tomar, [*Subplanes of order 3 and maximal arcs in projective planes of order 12*, v1](https://hexagonmath.org/2611.00389v1), Definition 3.3 and Lemma 7.4. No absolute priority claim; underlying incidence arguments are not formalized in Lean here.
