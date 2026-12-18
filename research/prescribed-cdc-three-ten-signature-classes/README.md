# Eight disjoint-missing K5 controls with two unequal stems, and three ten-signature classes

Let a physical cubic tree contain eight pair-only rooted twigs with distinct supports K5 minus two disjoint edges. Distinguish any two further rooted components, all ten components pairwise disjoint. Then there is a proper colouring with rank eight on the eight pair-toggle columns of the five marks, and with different nonzero hues on the two additional stems. There is no bound or assumption on the rest of the physical tree. The stronger three-auxiliary nonmonochromatic theorem does not by itself imply this prescribed two-stem inequality.

Exact proof uses the previously independently verified adaptive projected-event method. At fixed pair twig stem c, each pair provides both relative literal cherry loads; their difference is c(e_i+e_j). Failure of rank uses the 255 normalized nonzero five-mark duals, each forcing the perpendicular hue on precisely the supports with distinct dual endpoints. Add three bad patterns for the two auxiliary stems both equal to one fixed hue. As before, at a fixed tuple of temporarily collapsed parent hues, AND the failure ORs for every allowed T/A sister choice and any endpoint cap transfer. The physically allowed local subsets are identical to the three-auxiliary packet, including the h=1 flags and the two independent rooted cap choices. Restore all palettes, project unwanted parent literals and test strict union upper bounds. For undecided rows compute the exact avoiding truth table on at most six retained coordinates. The stronger shape-support gate verifies the table against every labelled reduced cubic shape and every identity/inequality flag vector. This step proves existence, not a numeric probability bound. All h>=2 physical paths permit the identity equality realization along actual hue transitions. An ordinary core of this size has at least three leaves, so the two-variable corner case can safely require an unequal pair.

The exact geometry census:
* Two sister groups give 525 pair orbits under the eight K5-minus-disjoint-two automorphisms and the independent exchange of the two anchors. 180 have strict numeric bound.
* Three sisters with all pairs hard give 2,312 triple orbits, 1,802 numeric. If four or more actual sisters have every triple hard, they contain an enumerated quadruple. All 463 such quadruple orbits are numeric.
* Exactly three sisters occur in a three-arm internal tree with four intermediate degree-two vertices, giving at least one cap. Every one of the 24,480 possible triple-cap rows passes: 24,264 numeric and 216 by exact support.
* Exactly two sisters are the ends of an internal path with six intermediate vertices. Try either end cap (16,560 cases, 12,310 numeric). If both actual endpoint caps fail, their extra singleton tags are distinct; enumerate all 19,969 needed double caps. 18,418 numeric, 1,551 exact support. Every actual path is covered.

Two structurally different DNF engines compare every numerical score and support decision, and a separate rooted-split literal geometry checker independently verifies the union's 48 distinct projected truth tables (28 dimension four and 20 dimension five). All geometry inputs generated in the source replay. Ordinary Lean checks local projection, palette and finite XOR facts; the full C++ census is not claimed kernel-elaborated.

## Three of fifteen ten-signature classes

Take ten disjoint actual pair-only controls on six marks. Their supports miss five edges of K6. Suppose some mark r is incident to exactly three of the missing edges, and the other two missing edges are disjoint. The eight controls among the other five marks are exactly the rank basis above. The two supports containing r are the two distinguished stems. Make those stems unequal, use their independent pair directions to correct the desired r load, then correct the remaining five loads with their eight spanning columns. Any balanced target is achieved, without robustness. The graph census independently generates exactly 15 missing-five graph types and exactly three satisfying this condition, represented by:
* 01 02 03 12 34;
* 01 02 03 12 45;
* 01 02 03 14 25.

No claim about the other twelve classes is made here.

Run sh replay.sh with C++20, Python 3 and ordinary Lean. It re-generates all inputs and reproduces both numerical and geometric exact calculations.
