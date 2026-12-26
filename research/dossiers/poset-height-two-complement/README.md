# Balance for a chain with four-element N or complete-bipartite height-two complement

**Status: written finite reduction plus external exact exhaustive computation [COMPUTED], draft.** Independent written and arithmetic review pending. No Lean, priority, or merge claim.

## Exact statement

Suppose P partitions into a chain A and a four-element induced subposet Q of either type:

- N: Q has precisely 0<1, 0<3, 2<3;
- K2,2: Q has precisely 0<1, 0<3, 2<1, 2<3.

The statement is that P has a 1/3-balanced pair. The earlier disjoint 2+2 case is a separate draft [#346](https://github.com/derekblair/math-proofs/pull/346); together these are the three height-two induced complements having two vertex-disjoint comparable pairs. They do not encompass arbitrary coheight-four or width-three posets.

## A. Exact gap profile

Write A=a1<...<an. For each q define l_q as the number of A-elements below it, u_q as n minus the number above it, and L_q=u_q-l_q. In any extension the number g_q of A-elements before q belongs to [l_q,u_q]. L_q counts precisely the incomparable chain elements. Along each Q-comparison y<z, both l_y≤l_z and u_y≤u_z. For any incomparable y,z the two closed integer intervals overlap, equivalently l_y≤u_z and l_z≤u_y; otherwise A would force a relation. These conditions suffice for the encoded Q order to remain induced: any path from y to z using an A-segment would require u_y<l_z by monotonicity along the Q-relations on each side.

For a fixed linear extension σ of Q, gap assignments are weakly increasing in σ and lie in the given intervals. They are in bijection with extensions of P restricting to σ, including equal gaps.

Deleting an A-element comparable to every Q-element amounts to deleting a universally comparable element of P. Each extension of the deletion has exactly one reinsertion position, so all remaining pair probabilities are unchanged. Repeat until every A-element is incomparable to at least one outsider. This preserves the induced Q and the desired property because Q is nonchain. In the resulting profile n≤Σ L_q, the union of the incomparable chain intervals covers A, min_l=0, and max_u=n.

## B. Analytic cutoff

Assume P has no 1/3-balanced pair. For each outsider q choose the least gap t_q with Pr(g_q≤t_q)>2/3. Then Pr(g_q<t_q)<1/3 and Pr(g_q=t_q)>1/3, since every proper cumulative probability corresponds to a comparison with A and cannot lie in the closed balanced interval. The analogous endpoint inequalities hold if an interval has a single gap.

Let q be a minimal element of Q with k maximal successors (k=1 or 2 in the two types), and put c=4-k. Conditional on a full extension of P minus q, q is uniform among legal insertion slots. The allowable gap interval starts at l_q and ends at the earlier of u_q and the first successor gap. There are at most c-1 extra legal slots beyond one per feasible A-gap: the k successors all come after the allowable insertion positions; only the other 4-k-1 outsiders can add extras, and clipping a final gap cannot increase that number.

If gap t_q is feasible, there are at most c slots in it and at least t_q-l_q earlier slots. Hence the conditional atom is at most c/(c+t_q-l_q), and the same inequality holds after averaging. Since the atom is greater than 1/3, t_q-l_q≤2c-1. By order duality, for maximal z, u_z-t_z≤2c_z-1, where c_z=4 minus its number of predecessors.

In N, every maximal successor has c_z≤3, so t_z≥u_z-5≥u_q-5. Suppose L_q is at least the cutoffs below, and set h=u_q-5; it is then a positive chain index. On the common event E that g_z≥h for every successor z of q, the legal insertion range of q extends through at least h. Each comparison A_h<z has probability greater than 2/3 because h≤t_z. The Fishburn–Shepp (XYZ) inequality, including its standard multi-comparison form for a common marked element, gives Pr(E)>(2/3)^k. See Aires–Kahn, [Variance vs. range for linear extensions, §2 Theorem 2.1](https://arxiv.org/html/2510.26134v1). This event depends only on the deleted-q extension, so the conditional uniform insertion statement applies unchanged given E.

On E at most t_q-l_q+c≤3c-1 legal slots have g_q≤t_q. There are at least h-t_q≥L_q-5-(2c-1) late slots. Thus:

- k=1, c=3: at L_q≥18 there are at most eight early and at least eight late slots. Conditional early probability ≤1/2; since Pr(E)>2/3, total early probability is strictly less than 2/3, a contradiction.
- k=2, c=2: at L_q≥23 there are at most five early and at least fifteen late slots. Conditional early probability ≤1/4; since Pr(E)>4/9, total early probability is strictly less than 1-(4/9)(3/4)=2/3, a contradiction.

By duality the same degree-specific cutoffs apply to maximal outsiders. In N the individual widths are therefore at most [22,17,17,22], in label order [0,1,2,3], so n≤78.

In K2,2 each maximal successor has c_z=2, so replace 5 by 3 in h and the late-slot estimate. For k=2 and L_q≥21, the late-slot bound is L_q-3-3≥15; the same contradiction applies. Every L_q≤20 and n≤80.

## C. Complete normalized enumeration

All endpoints are integers. Loops below include endpoints and ties; empty ranges contribute zero.

N: pick width w0∈0..22, width w2∈0..17. Normalize min(l0,l2)=0. In case I set l0=0 and l2∈0..w0. In case II set l2=0 and l0∈1..w2. Put u0=l0+w0 and u2=l2+w2. These choices exactly encode overlap of incomparable minima and avoid duplicate zero cases. Then:

- l1∈l0..u2, u1∈max(l1,u0)..l1+17.
- l3∈max(l0,l2)..u1, u3∈max(l3,u0,u2,l1)..l3+22.

This enforces the monotone comparable endpoints and overlap of the other two incomparable pairs 1∥2 and 1∥3. Set n=max(u1,u3). The three incomparable-pair overlaps ensure the union is connected, so this is the normalized universe. Total 313,271,379.

K2,2: swap the two minimum labels and separately the two maximum labels, keeping ties, to set l0=0 and l1≤l3. Then:

- u0∈0..20, l2∈0..u0, u2∈l2..l2+20.
- l1∈l2..max(u0,u2), u1∈max(l1,u0,u2)..l1+20.
- l3∈l1..u1, u3∈max(l3,u0,u2)..l3+20.

The upper bound on l1 says there is no A-element between the union of minimum intervals and the union of maximum intervals incomparable with none of Q. All other bounds impose the required endpoint monotonicity and overlap for the two incomparable pairs. Set n=max(u1,u3). Total 227,925,720.

## D. Exact counter and verification

The six possible interleavings of the two ordered pairs 0<1 and 2<3 are filtered by requiring 0<3 for N and also 2<1 for K2,2. For each admissible σ reorder the intervals into σ order, tighten lower endpoints by prefix maxima and upper endpoints by suffix minima, and return zero on any empty interval.

Inclusion-exclusion on the three adjacent strict-decrease violations counts the weakly increasing gap vectors. A selected run [i,j] of violations is a strictly decreasing list of j-i+1 distinct numbers in [l_j,u_i], because endpoints are monotone after tightening. Its count is binom(u_i-l_j+1,j-i+1), treating too-small intervals as zero. Distinct blocks are independent in each inclusion-exclusion summand. Sum over the eight consecutive-block partitions with sign (-1)^(4-number of blocks), then over all admissible σ.

Pair numerators are exact: for two outsiders sum only σ with the specified orientation; for q<A_j clip u_q to j-1. A numerator F is balanced exactly when E≤3F≤2E. Monotone cumulative search finds the smallest gap reaching E/3; if that jumps above 2E/3 there is no A-partner for that q. Comparable pairs never pass this test. Every unresolved profile is printed and causes a nonzero exit status.

Signed int64 suffices: n≤80, at most six outsider orders, at most 81^4 assignments per order. All inclusion-exclusion intermediates and threefold comparisons are far below 2^63. The binomial table through 99 covers every interval.

Replay:

    g++ -O3 -Wall -Wextra -std=c++17 census.cpp -o /tmp/coheight-h2
    /tmp/coheight-h2 1 0 22
    /tmp/coheight-h2 2 0 20

Expected final lines (mode, total, outsider-pair witnesses, chain/outsider witnesses, unresolved):

    TOTAL 1 313271379 163807537 149463842 0
    TOTAL 2 227925720 108402376 119523344 0

The author run completed all 44 shards with zero unresolved. N.log and K22.log give the shard receipts. The same counting formula was checked on 10,000 random bounded gap instances against literal recursion before these runs; the N and K2,2 profile counts were separately reconstructed by independent JavaScript loops as denominator checks. This is not an independently replayed full census.

SHA-256:
- census.cpp: 52ba9b3bd86eeea3d6c7e7bf45353c177876410153145efe7aa1048da9115c1f
- N.log: c39814298b33451c92bfd6b45ec33e5025140e08a09ad99c0fc6d2df36c84ee5
- K22.log: 506f93ddcf7e12765dd1594900010c2056215541cb0885da60203277418eb4e0

## E. Scope and related work

This draft is a restricted application of Shepp's inequality and an exact integer enumeration, not a theorem about height-two P in general (P itself need not have height two), and not a resolution of width three. The prior [Aires–Kahn](https://arxiv.org/abs/2510.26134) qualitative bounded-range theorem already addresses large incomparability degree at fixed width; [Aires–Chan–Pak–Panova](https://arxiv.org/abs/2609.30888) is broader. The recent [Fathi working paper](https://zenodo.org/records/23933091) contains a claimed one-deletion-to-width-two and no-two-disjoint-triples theorem; its scope and proof have not been independently established in this draft. It may overlap subcases, and no priority claim is made. Independent written and full arithmetic replay and Lean formalization remain pending.
