# Five anchors with exactly one comparability

**Theorem (no input order cap).** Let a finite poset have a five-element subset inducing exactly one strict comparability, and suppose that deleting these five elements from its undirected Hasse graph leaves no edges. Then it has a pair whose orientation probability in a uniform random linear extension lies in [1/3, 2/3].

This extends the [five-incomparable-anchor case](../integrity-six-five-antichain-full/README.md) to the next anchor shape. It does not establish all five-anchor shapes or the unrestricted conjecture.

## Structural bound

Label the unique anchor relation x < y. Write L for outsiders with a nonempty anchor upper set and no anchor below, U for those with a nonempty anchor lower set and no anchor above, and M for those with anchors in both directions. An outsider with neither is isolated and may be removed without changing pair probabilities on the remainder. No outside cover edge survives the deletion, so each vertex in L is minimal, each in U maximal, and all outside comparisons factor through some anchor.

Any vertex in M is above x and below y, and incomparable to the other three anchors. Its predecessor set consists of x and every outside vertex below x; its successor set consists of y and every outside vertex above y. This follows by following a saturated path to the final anchor before the middle vertex or to the first anchor after it. Hence any two M vertices have identical strict predecessor and successor sets and may swap, giving an exact half pair. Within L or U, any two equal anchor supports also have identical strict comparability neighborhoods, by path factorization and minimality/maximality. So in a counterexample there is at most one middle vertex, and the two outer support families have no repeats.

The rank-swap and cut proof from the incomparable case applies to L and U even though x < y. Its needed facts were: a lower vertex is minimal, an upper vertex is maximal, and every strict successor of a lower vertex factors through an above-anchor (including the successor itself if it is an anchor), with the dual statement for U. All still hold. The cut argument labels anchors by their strong-majority order, now necessarily ordering x before y, and only used the size of directed differences of supports; two anchors need not be incomparable for that argument. It gives L+U at most 17, each side at most ten, and the smaller side at most eight. Thus a normalized counterexample has at most 23 vertices. Dualize if necessary so that the upper family is smaller. Duality preserves the unique-relation shape.

## Conservative finite generator

An upper outsider's anchor support is a nonempty order ideal in the five-anchor poset; a lower outsider's support is a nonempty filter. There are 23 choices of each. The generator quotients the first family by the six simultaneous permutations of the three isolated anchors, then emits every compatible opposing family whose size is at least k, at most ten, and whose combined outer size is at most 17.

The compatibility filter only removes candidates already certified by Zaguia's [very-good-pair criterion, Definition 5 and Theorem 2](https://arxiv.org/abs/1610.00809). For two same-side supports S and T, their directed difference consists of S minus T plus opposite-side witnesses whose supports meet S and avoid T. A middle vertex can be counted as an additional witness: its effective support is {y} as predecessor of an upper outsider, or {x} as successor of a lower outsider. If the anchor difference is empty the whole difference is empty; if it is a singleton then all the witnesses are comparable with that one anchor. With at most one witness this difference is a chain. When both directed differences are certified chains the whole poset has a balanced pair. Differences with two or more anchors or two or more witnesses may be chains or not, and the code conservatively permits them.

Thus keeping a same-side pair requires an anchor difference of size at least two in one direction, or at least two eligible witnesses in one direction. The generator initially applies this only with the optimistic universe on the other side, then builds the actual opposing compatibility graph and walks its cliques. At a partial clique it prunes only when even all remaining clique-compatible support choices cannot provide enough witnesses for a designated first-family pair. It rechecks the true witnesses at each emitted candidate.

## Exact chamber and literal counts

There are 60 possible strict orders of the five anchor times respecting x < y. Conditional on one such chamber, each lower and upper outsider contributes the length of its allowed interval, as in the [factorial-basis evaluator](../integrity-six-five-antichain-mid/README.md). A single middle outsider contributes time(y) minus time(x), so at fixed total degree the chamber weight is the exact difference of two GMP weights, one incrementing time(y)'s exponent and one incrementing time(x)'s. All comparisons between outsiders are already enforced by their anchor intervals. The shortcut uses outward integer dyadic floors; the two possible sums each have at most 60 terms, so adding 60 to each upper enclosure is safe. Each failed dyadic certificate uses full GMP comparisons. The comparable anchor pair x,y is not tested.

| Middle vertices | Normalized retained rows | Anchor pass | Literal all-pair follow-up |
|---:|---:|---:|---:|
| 0 | 1,130,608 | 1,130,608 | 0 |
| 1 | 4,040,753 | 4,040,733 | 20 |
| Total | 5,171,361 | 5,171,341 | 20 |

The 20 anchor misses all have a balanced anchor/outsider pair. Their witnesses, total extension counts and oriented counts are in [resolutions.txt](resolutions.txt). These use an independent arbitrary-precision ideal recurrence deleting currently minimal vertices, not chamber arithmetic. That same recurrence independently checks both total and oriented counts on 20 further instances, one for every size and middle flag plus an additional maximum-order instance for each flag; see [audit.txt](audit.txt).

Run [verify.sh](verify.sh) from the pinned Lean project. It checks the rank exchange for twins, the middle-interval subtraction and exact order-cap arithmetic in Lean, rebuilds and replays all 5.17 million normalized cases, and compares the independent exact witnesses. The structural normalization and terminal C++/Python enumeration are not end-to-end Lean. The proof was developed as a follow-on to the five-incomparable-anchor reduction; no publication priority is claimed.
