# Eight K5 controls with three auxiliary stems; six eleven-signature classes

A physical cubic tree contains eight pairwise vertex-disjoint rooted pair-only twigs. Their support pairs are exactly K5 minus two disjoint edges. Let three further rooted components be distinguished, with all eleven components pairwise disjoint. There is a proper physical colouring in which (i) the eight F2² pair-toggle columns on the five marks have full rank eight, and (ii) the three auxiliary stem hues are not all equal. No quotient robustness, topology, or other leaf restrictions are imposed. Unselected components can be coloured at arbitrary given nonzero incoming hues.

This is an exact finite adaptive stem-colouring proof. Combined with the preceding K5-minus-one and two unequal stems theorem it proves arbitrary balanced six-mark loads for six of nine possible eleven-signature graph types, not for all eleven signatures or all robust six-mark trees.

## Rank and group models

At fixed stem c, each actual support-pair twig permits the two literal relative cherry loads. Their difference is c times the pair support, independently switchable in disjoint controls. The span on five marks has dimension eight. Its failure is witnessed by a nonzero normalized dual z=(0,z1,...,z4) with each zi in F2². On each present signature edge with unequal dual values, the sole annihilating nonzero hue is perpendicular to their difference. There are 255 such partial bad clauses. Add the three clauses stipulating that each auxiliary stem has the same specified hue; these encode failure of the auxiliary condition, not a rank defect.

Select physical sister groups in the reduced eleven-tag hull. Their two tagged pendant paths meet at one fork. At parent hue s, the T mode uses both orderings of the two colours other than s; this is legal if either both paths or neither path have exactly one unary step. The asymmetric A mode uses (s,u) or (u,u), for either u≠s with the one-step path first, when exactly one path has one unary step. For a physical cap, attach the extra tag from the next vertex along a sister arm. Select the two child hues at the cap fork; transfer to the previous sister fork and the extra singleton by equality unless a shaft has exactly one unary step, in which case choose either unequal colour. These subsets are legal: an h=0 path forces equality, h=1 forces inequality, and h≥2 gives every endpoint hue in the complete three-state walk. The cap flags cover every physical realization.

Replace the chosen group subtrees by leaves on their parent stems. At any fixed parent tuple, failure of one local option is the union of its compatible bad dual/auxiliary prescriptions on otherwise untouched colours. The AND over all local options gives the exact avoidable-failure DNF. Reinstate all palettes and append corresponding parent hue literals; one may forget any subset of the parent literals before removing duplicate/subsumed terms. Forgetting only enlarges the failure set. Strict upper bound below one suffices for existence. Single-term probability weights come from the previous shape-independent prescribed-leaf bound, with the already established at-most-1/6 for any two given hues on two distinct ordinary core leaves. Do not add independence assumptions.

## Exact joint-support refinement

Sometimes the union upper bound is at least one even though the projected event cannot cover any physical core. In these rows project further, to a chosen set of at most six relevant leaf coordinates: erase all other literals, so avoiding the enlarged event remains sufficient. For each projected DNF compute its avoiding colour truth table.

For m≥3 retained coordinates, the selected subtree of those actual leaves, after suppressing degree-two vertices, is one of the ordinary unrooted **labelled** cubic trees with m leaves. On each connecting shaft take flag 1 if it has exactly one physical unary step, forcing endpoint hues unequal; otherwise use flag 0, requiring equality, which is always feasible for its actual length. Every actual shape is covered by choosing that arbitrary vector of 0/1 flags. An avoiding colour truth table is universal if for *every* labelled shape and *every* flag vector some properly coloured topological realization has an avoiding leaf tuple. All unselected branches along path extensions can be coloured afterwards. For m=2 the ordinary core has at least one internal vertex on the path between these leaves, so an unequal avoiding pair suffices (valid at any h≥1); for m≤1 the direct allowed-tuple criterion suffices.

Primary enumerator generates labelled trees by incremental edge subdivision to insert each next leaf, with unique inverse deletion of the newest leaf. For each possible tuple of branch-end pendant hues, precompute bitsets of exterior flag vectors compatible with an avoiding leaf tuple. Independently permute three hues at each branch; use the resulting *internal* flags to index the union of the exterior masks. Full coverage certifies the truth table. Normalizing the first branch by a common palette permutation is safe because the truth tables were constructed from DNF clauses closed under common palette permutation.

The independent truth-table verifier instead generates rooted unordered binary leaf splits away from leaf 0. For each explicit avoiding tuple, separately propagates attainable masks of all flags at each subtree, combining the two child hues and their flags, including the root flag. It does not use normalization, primary tree construction, or primary bitset factorization. A separate packed-mask cover evaluator regenerates all adaptive DNF constraints and accepts a geometry-rescued row only if one of its own projected truth tables occurs in the independently checked certificate set. This is an exact support test; no false numerical probability is attached to rescued rows.

## Complete geometry replay

Aut(K5 minus two disjoint edges) has size eight; independently permute the three auxiliary stems, giving action size 48. Family coverage is by the number of sister groups in the reduced eleven-tag tree. All choices of T/A roles, available tags and local flags are enumerated, quotienting applicable groups under these actions.

* There are 537 two-sister rows (260 strict by weights). Enumerating the labelled hard-pair triangles gives 1,947 triple orbits (1,421 strict). All-hard-triple quadruples give 193, of which 169 strictly weighted and 24 geometry certified. Thus four or more actual sisters are handled.
* For exactly three sisters, there are nine internal vertices; three degree one, one trivalent, five degree two. At least one arm has an adjacent degree-two vertex, so yields a cap. All possible rows from still-hard triples and their available cap/flag combinations total 31,560; 29,154 strict and all 2,406 others geometry certified.
* For exactly two sisters the internal shape is a path with seven intermediate vertices. There is one available adjacent extra singleton at either end and those extras are distinct. Test 15,512 one-cap rows (9,976 strict). If both observed one-cap choices fail, the distinct extras give one of 32,020 simultaneous two-cap rows, of which 20,352 strictly weighted and all 11,668 others geometry certified. Thus the last shape is covered.

These calculations are exact and preserve adverse group choices. Rows with only one sister never arise (the internal tree has at least two degree-one vertices). Input generators do not assume probability or geometry success outside the checked flags.

## Eleven of fifteen pair supports on six marks

Let eleven disjoint pair-only twigs on six marks have distinct supports. Consider the graph of four missing pairs. There are nine isomorphism classes, independently generated in graph_cases.py.

If a mark r has exactly three incident missing pairs, its two present signature twigs are auxiliary stems, while the remaining five marks have all but one signature. The preceding K5-minus-one anchored theorem fixes full rank there and makes the two rare stems unequal. Their rare-load toggle directions span F2². First fix the rare mark load to any target, then balance the other five by the control span. This covers the paw, fork, and three-star plus disjoint edge.

If some mark r is incident with exactly two missing edges and the other two missing edges are disjoint, its three own signature twigs serve as the auxiliary stems here. The remaining five have K5 minus two disjoint edges; their eight directions span. At least two of the three rare stems have different hues and correct rare to any desired target. Then adjust the other five by their already selected rank law, as total change is balanced. This covers the triangle plus edge, four-edge path, and three-edge path plus disjoint edge.

The missing four-star, four-cycle and two disjoint two-edge paths are not included. No completeness or novelty claim beyond this exact theorem is inferred from the partial count.

## Verification

Run sh replay.sh with C++20, Python 3 and Lean. Sources generate every geometry input. Numerically and geometry-certified decisions are kept separate. Ordinary Lean verifies the abstract implication of dropping literals, palette calculations and the finite four-element XOR identities. The rank geometry verification is two independent exact C++ checkers, not asserted to be a Lean graph theorem.
