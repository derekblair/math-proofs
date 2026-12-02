# Adjacent-majority threshold: exact scoped results

None of the following settles the unrestricted adjacent threshold or the 1/3–2/3 conjecture itself.

## Direct transfer from an endpoint interval

Fix a poset with no ties and a transitive majority ranking, and an incomparable chord x<maj y. If every label in the canonical interval [x,y] is above x in the poset or below y in the poset, the two sets are disjoint and form a label partition. Traverse the segment from x in the first set to y in the second: there is a consecutive pair (u,v) with x ≤P u and v ≤P y. The event y<ext x implies v<ext u, so the adjacent minority is not smaller than the chord minority. In particular any threshold obstruction must have a 3-antichain x,z,y inside EVERY balanced chord; width-two posets with strict majority even have an adjacent maximizer. Kernel audit: `BalanceAdjacentChord.lean` (endpoint crossing and event-count monotonicity, not entire width-two corollary).

## Weak-order-only obstacle

On 0,1,2,3,4 take the union of the principal weak-order ideals below 12403, 03142 and 23014, where a downward cover swaps adjacent inverted values into natural order. This is a set of 16 equally weighted words. Minority numerators in pair order 01,02,03,04,12,13,14,23,24,34 are (5,6,1,1,5,5,0,4,2,4); all <8, so strict majority is 01234. Every adjacent minority ≤5/16<1/3, but (0,2) has 6/16. Only 1<4 is unanimously imposed; 01423 respects it but is absent, so the family cannot be a poset's extension set. Search/exact enumeration `adj-weak-ideal-obstruction.py`. A direct characterization highlights the missing assumption: any nonempty family geodesically convex in the permutohedron (all shortest paths stay inside) is the extension set of its unanimous pair relation. Otherwise take an absent word satisfying all unanimous comparisons and a family member closest in Kendall distance. The member must have an adjacent inverted pair relative to the absent word, and another family member must put that pair as the absent word does. Swapping that adjacent pair gets closer and lies on a shortest path between family members, contradiction. Thus full geodesic convexity is essentially the actual poset model, not a weakening.

## Triple tests

Actual 15-label strict-majority poset, using integer predecessor masks:
`[0,1,0,5,1,30,5,11,55,50,93,248,2999,2623,11487]`.
It has 59,754 extensions with canonical ranking `[0,2,1,4,3,6,5,7,9,8,11,10,13,12,14]`. Triple (8,11,10) has its six order counts (13596,7434,9306,7614,9321,12483) in lexicographic order on the triple's formal positions. Short minority numerators 29403,29238 and outer 29418 disprove strong-max stochastic transitivity in actual strict-global-majority posets; the differences are small and this says nothing against the 1/3 threshold. Independent exact ideal DP: `adj-chord-triple-replay.py`.

These two barriers are deliberately scoped: the synthetic example rules out relying only on weak-order downward closure, and the actual poset rules out a particular stronger probability inequality even when the whole majority order is transitive. The adjacent 1/3–2/3 threshold itself is not refuted.
