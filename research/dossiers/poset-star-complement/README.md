# Balanced pairs for a chain plus a four-element star

**Status:** written finite reduction and complete exact author computation. Not Lean-verified, not independently replayed at this head, and no priority claim.

## Statement

Let a finite poset be the disjoint union, as a set, of a chain A and four elements inducing the poset q<z1,q<z2,q<z3 (the three leaves mutually incomparable), or its order dual. Relations between A and those four vertices are arbitrary. Then a uniformly random linear extension has a pair with either ordering of probability in [1/3,2/3].

## Finite reduction

Write A=a1<...<an. For an outsider y let g_y count chain elements before y; l_y counts chain predecessors, and u_y is n minus chain successors. Allowed gaps are exactly [l_y,u_y]; monotonicity of both endpoints for comparable outsiders follows from transitivity. To realize any t in y’s interval, set all outsider gaps to max(l_i,min(t,u_i)) and order all outsiders sharing a gap compatibly with their relations. In particular L_y=u_y-l_y counts chain incomparables.

In a hypothesized counterexample, the discrete CDF of each g_y jumps from strictly below 1/3 to strictly above 2/3 at its majority gap t_y: the genuine chain comparisons are precisely the CDF through gaps 0,...,n−1, and the two sentinel probabilities are zero and one. Consequently each majority atom exceeds 1/3. Conditional on a linear extension with an element deleted, all insertion slots compatible with the poset are equally likely, and the feasible chain gaps form an interval.

Reflect the poset so each z is minimal with sole successor q, and q is maximal with all other outsiders predecessors. For z the feasible interval after deletion starts at l_z and ends at min(u_z,g_q); only the two other leaves can add slots beyond one per gap because the partner clips its own final gap. In a fiber containing t_z the atom is at most 3/(3+t_z-l_z): there are at least t_z-l_z earlier slots and at most three at t_z. Thus t_z≤l_z+5. For q in this orientation, there is one insertion slot per feasible gap, and the feasible interval always ends at u_q; the majority gap s_q is therefore at least u_q−1 by the dual endpoint bound with one slot. On the event g_q≥s_q, of probability strictly greater than 2/3, the feasible z interval extends through u_z−1 since u_q≥u_z. There are at most eight early slots through t_z and at least L_z−6 later slots. If L_z≥14, the conditional early probability is at most 1/2 on that event. Its unconditional value is then strictly below 2/3, a contradiction. Hence every leaf has L_z≤13.

Return to the original orientation. Now l_z≥u_z−13≥u_q−13 for every leaf. Thus after deleting q the feasible interval always includes every gap from l_q through u_q−13 whenever the latter endpoint is at least l_q. There is one legal slot per feasible gap, so t_q≤l_q+1. If L_q≥15 then in every fiber there is at least one late slot and at most two early slots. The early probability is at most 2/3, contradicting the majority jump. Hence L_q≤14.

An A-element comparable to all outsiders is comparable to every element; it can be deleted and reinserted uniquely into every linear extension. Delete such elements, which does not change any other pair-order probability and preserves the star. Afterwards n≤14+3·13=53. The all-zero length case is allowed.

## Exact normalized profile count

Now l_q=0 since l_q≤every leaf’s lower endpoint and otherwise the first A-element is universally comparable. Also min(l_z)≤u_q, otherwise a chain element after the center's upper endpoint and at or before all leaves' lower endpoints would be universally comparable. All leaf intervals overlap pairwise: two disjoint intervals would force a leaf comparison through the chain. These requirements imply each l_z≤u_q+13 (the leaf starting first extends at most 13 gaps). The program visits u_q=0,...,14; each leaf has l_z≤u_z≤l_z+13 and u_z≥u_q. It sorts the three interval types lexicographically and keeps ties. Its three loop inequalities enforce pairwise overlap, and the outer loop enforces min(l_z)≤u_q. Thus it includes every required profile up to permuting leaf names. It reconstructs n=max upper endpoint, as any suffix after that point would have been universally comparable. The inequalities ensure the poset encoding is valid (any path between different leaves would have to use A and force disjoint intervals).

## Counting by equality of gaps

Fix center gap g. Intersect the three leaf intervals with [g,∞), obtaining I1,I2,I3. The center precedes the leaves, including those in its own gap. For a given leaf gap tuple the number of legal outsider orders is 1 for three distinct gaps, 2 for exactly one tied pair, and 6 for a triple tie. Thus the total for fixed g is

    |I1||I2||I3| + Σ_{i<j}|Ii∩Ij||Ik| + 2|I1∩I2∩I3|,

where k is the remaining index in each term. Let d(I,J) count strictly increasing gap pairs minus strictly decreasing pairs. The signed ordering count for leaves i,j at fixed g is

    |Ik| d(Ii,Ij) + d(Ii∩Ik,Ij) + d(Ii,Ij∩Ik).

Indeed ties between i and j contribute zero signed difference; for distinct gaps exactly the two possible ties with k supply additional orders. The interval strict-increase count is the sum over y∈J of clamp(y−min I,0,|I|), evaluated by differences of triangular numbers. Empty intervals contribute zero. Summing over g yields E total and D signed difference. A leaf pair is balanced iff 3|D|≤E. Center/leaf and chain/chain pairs are comparable. For a chain/outsider query, clip the queried upper gap and count again (for the center, shorten the g loop); binary search the monotone count for the first gap crossing E/3. A count is balanced iff E≤3F≤2E. The sentinel F=E cannot pass. All arithmetic uses exact signed 64-bit integers; E is bounded by 6·54^4, and totals are tiny compared to 2^63.

## Replay

    g++ -O3 -std=c++17 -Wall -Wextra -Werror star-census.cpp -o /tmp/star-census
    /tmp/star-census

Expected final line:

    TOTAL 6638868 4774912 1863956 0

The columns are profiles, balanced leaf pair, balanced chain/outsider pair, unresolved. The first line checks 55,566 literal controls (all three leaf intervals in gaps 0..5 and all center upper bounds 0..5) by enumerating every gap tuple and all six leaf permutations, testing totals and signed differences. See full.log for 15 exact shard counts.

Source SHA-256 cd7a1d1c1bfb42cec857f1a48fc3511848ca24b9b65d7b699c2ef5a36524a56c; log SHA-256 2ffa3f46949b42fe10dc481a15c11aad08e38468895400140c3dcb41410be297.

## Scope and prior work

This is an independent restricted case alongside the chain-plus-disjoint-2+2 result in PR #346 and the separately tracked two-minimum/two-maximum cases. It does not prove the full conjecture, every width-three poset, or all co-height-four posets. December 8, 2026 searches for chain plus star/claw, coheight and balanced pairs did not identify the same general class. Compare the [survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf), the [fixed-width asymptotic results of Aires and Kahn](https://arxiv.org/abs/2510.26134), and the distinct [split and co-height ≤2 claim](https://mathematics.distributed.systems/problems/open-poset-one-third-two-thirds.html). The missing exact match is not a claim of priority. No human peer review or independent source replay is claimed.
