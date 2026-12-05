# A strip pumped by the runs of active ports

This is a uniform result for any jump k ≥ 2. Let w = k+1. Index the pending mask by the outer port 0 followed by the k inner ports in queue order. Suppose the cyclic mask A has no two consecutive zeros, including across the end. Then there is an explicit width-w endpoint-free strip passing all active ports from left to right. If A has a zero, the matching induces one permutation cycle of length t for each maximal cyclic run of t consecutive ones. For the all-ones mask the cycles have lengths 1 and k.

Consequently a width-w times the lcm of the cycle lengths strip realizes the identity matching on A. This proves existence for every cyclic mask with no adjacent zero, not only masks containing one of the alternating extremes. It does not yet handle arbitrary masks or prove the general Pensaert conjecture.

## Construction and proof

At a column, let a and x be its two incoming bits, and b, y and s its outgoing outer, outgoing inner and spoke bits. Degree constraints are a+b+s = x+y+s = 2. Say a strip is through-only at each column if neither an incoming pair is joined to each other nor an outgoing pair joined to each other. In particular the only allowed choices are (b,y,s) = (1,1,0) when (a,x)=(1,1), (x,a,1) when exactly one is active, and no choice when both are inactive. All active incoming edges therefore continue to an active outgoing edge and both vertices have degree two. Every selected component advances along the strip and is a left-to-right path.

In either allowed case the next mask is the cyclic left rotation of the current mask: the new outer bit is x, the other k−1 inner bits move up, and a is appended at the end. Thus the construction is allowed for w successive columns exactly when the starting mask has no neighboring zeros, and after w columns the support has returned.

To track the labels, use the same rotating coordinates. When exactly one incoming bit is active its label follows the rotation. When both are active, the labels take straight edges rather than switching from outer to inner or vice versa. In the rotating reference this has the effect of a transposition of the two active labels at the adjacent pair. Each cyclic adjacent pair is encountered exactly once. If there is at least one zero, the pairs with both bits active are the edges of a disjoint union of paths, one for each run of ones. A product using each path-edge transposition exactly once is a single cycle on the path vertices: at each step the new forest edge joins two disjoint components of the previously used forest, and its transposition joins the two existing permutation cycles. This proves the run lengths, including singleton runs. With all ones, all physical paths are straight. The outer label stays in place and the k inner labels undergo w shifts on the inner queue, i.e. one k-cycle.

## Exact common period for this through-only construction

A mask with a single zero takes a multiple of w columns to return to the same support. Its run gives a k-cycle. The remaining possible run lengths are 1 through k−2: to realize t in this range, choose two zeros separating runs of lengths t and k−1−t. A run of length k−1 would leave two cyclic slots and would require neighboring zeros, which is excluded; a single zero instead gives length k. Thus the least positive common width of this deterministic construction across all allowed masks is

    (k+1) × lcm({k} ∪ {1,…,k−2}).

This is not a lower bound for general local pumps, which may use intermediate cups and caps. The independent literal checker `node no-neighboring-holes.js` traverses each actual strip, including all masks for k=2 through 17 and deterministic samples through k=127: 29,200 masks and 2,565,374 interior vertices, with no failures.
