# Six full-five factors with a full-five seed

In a rooted trivalent tree with exactly five marks, suppose a carried path has six off-path arms each supporting all five marks, and the carried seed before traversing the lowest site also supports all five. Then the senior normalized rooted profile is the whole affine stem coset. Arbitrary intervening forks on these marks are allowed. This improves the previous seven-factor theorem specifically at five marks. It is a statement about exact realizable load sets, not a full proof of the six-mark question.

## Exact minimum low projection

Let p and v be the high and low mark words of an A-stem load; denote their attainable marginal sets on each child branch by P,V. Here p is even and v is odd. Given two child branches X,Y, exact fork projection rules are

    P_parent = V_X + V_Y
    V_parent = (P_X + V_Y) union (V_X + P_Y).

Addition is XOR sumset. One fork orientation gives high v_X+v_Y and low p_X+p_Y+v_Y. Within Y, the possible p_Y+v_Y words are exactly V_Y by tau invariance. The other orientation adds v_X+v_Y to the first low and gives the other summand, again by tau. Independence of each sumset's summands is across different children, not marginal coordinates of one child.

An alleged root with |V|≤6 has |P|,|V|≤6 in every proper descendant, because the exact parent low projection contains a translate of each child's high and low projections. Therefore it suffices to generate all exact width≤6 pairs of projections, while testing for full-support roots even when their high width exceeds six. The colour support is the union of nonzero marker positions across the two projections, as the previous scalar projection lemma proves. Start from the five leaves. Generate each exact fork satisfying both width conditions and stop only at closure. The C++ version exploits joint relabeling of both children, and the independent Python replay generates every actual labelled pair. They exhaust 23 orbit classes, 870 labelled allowed states by support (5,20,170,675,0) and reject every potential five-support root with low size ≤6. The exhaustive heart of the proof is small: the two implementations respectively check 8,375 and 378,885 joins. Thus a full-five supported seed always has at least seven actual low words.

## Two-direction high selection in dimension four

Let E be F2^4. Let D have full affine span and size≥7, and X,Y each have full linear span. There exist independent x in X, y in Y with D+span(x,y)=E.

To verify: translate and apply a change of basis so an affine basis inside D becomes {0,1,2,4,8} in four-bit notation. Discard all but two additional points, preserving a sufficient subset of D. There are exactly 55 extra pairs. Select any basis inside X, and try all 840 possible bases. Compute all y≠0 not giving a full translate with any independent x in this basis. In each of the 46,200 cases these bad y span a proper subspace (in fact a linear space of cardinality at most 2 after taking their span). Hence no spanning Y consists entirely of bad y. The Python verifier directly checks all points of each candidate translates and the full xor-span, no numerical approximations.

## The actual carried sumset

The backwards palette symbols, suffix recodings, and pairwise independent tau variations are as in the previous odd-factor full-seed theorem. For six selected sites, ordinary Lean checks all 32 Boolean gap patterns: choose four instances along axis X, two along Y, and end at forbidden axis Z=X+Y. The independent Python calculation composes literal colour permutations. A gap of length at least two can simulate a singleton skip, and cannot remove this existence result.

Choose high words from the four X factors greedily to form a full basis: each actual full-support arm has a linearly spanning high set. Choose high words from the two Y factors using the dimension-four lemma, with D the seed's attainable Y projection (recentered in the even word space). The suffix transports the seed A axis to Z, so D is either the seed's v or p xor v marginal, both having full affine span and size≥7. For each selected high word choose tau mates in the corresponding off-arm; these are two genuine internally realizable options. Freeze any off-arms skipped between. The selected off-arms' independent choices produce a complete translate of X·E+Y·span(x,y). The actual seed choices realize every coset of this subspace because D+span(x,y)=E. Their X coordinates cannot restrict the union because X·E already spans the entire first coordinate. The senior profile is the entire ambient affine load coset.

## Exact six-mark conditional bound

In the recursive finite kernel, a proper five-support exterior arm of an order-minimal robust six-mark noflow has at most five binary sites along any path in the ancestor-closed subtree of full-five supported vertices. Six would give the saturation theorem, hence a forbidden pure pair period by the proven merge-five test. Its suppressed binary tree therefore has at most 63 nodes, and after restoring at most 337 unary nodes per incoming corridor has at most 21,294 nodes. There are 21,295 proper children in the original rooted arm, each with a complete profile and all paired clipped cuts representable by at most 25 vertices (previous independently audited exact closure). The six-mark common core has at most 72,652 vertices. Keeping the complete compatibility states and robustness requirements, the aggregate order bound is

    72,654 * (63 * 338 + 1) * 26 - 2 = 40,226,340,178 < 2^36.

Dependencies: exact corridor pumping, the exact proper-four recursive kernel, the all-rank odd-factor full-seed proof, and the prior robust through-five result. No computational exhaustive search of this whole kernel is made or claimed.

## Replay and trust

Run `./replay.sh` (C++20, Python 3, Lean 4.27). Ordinary Lean checks the 32 palette schedules and numerical bound. The independent labelled projection closure and dimension-four finite lemma are exact source replay, not asserted to be kernel-formalized. No external data, solver, or network is used.
