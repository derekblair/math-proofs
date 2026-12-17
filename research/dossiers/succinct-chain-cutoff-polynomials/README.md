# Polynomial cutoff queries for succinct chain-poset extension counts

**Status:** written algorithm with independent written audit by Peter, exact author controls; not Lean-verified, a publication-priority claim, or a claim of fastest general poset algorithm. Separate from [#351](https://github.com/derekblair/math-proofs/pull/351) and [#356](https://github.com/derekblair/math-proofs/pull/356); neither is modified.

## Claim and input

Let A be a chain of binary-encoded length n, and let Q be r≥1 outsiders with each predecessor mask and permitted A-gap interval [l_y,u_y] in [0,n]. A legal extension is an outsider ordering obeying Q and a weakly increasing list of legal gaps. As in #351, the interval endpoints partition the n+1 gaps into at most 2r+1 blocks of constant eligible outsider set H.

We count extensions and find for each outsider y the smallest cutoff j∈[0,n+1] at which its probability of preceding the jth chain element reaches 1/3. The endpoints 0 and n+1 are sentinels. If E=0 stop (invalid data); otherwise check the first genuine cutoff j≤n for numerator at most 2E/3. This is sufficient to decide whether y has a 1/3-balanced partner in A.

**Bound:** O(r³2^r+r² log(n+1)) arithmetic operations plus endpoint sorting; O(r2^r) big-integer slots. This is a bound in an arithmetic-operation model, not a bit-complexity or measured-runtime assertion. In contrast, binary search with repeated complete #351 counts costs O(r⁴2^r log(n+1)) arithmetic for r outsiders. All-outsider pair queries are separate (#356).

## Block frontiers

For a block of L legal gaps with eligible set H, define T on vectors indexed by placed masks I: T places one eligible outsider with required predecessors in I; it is nilpotent with T^(r+1)=0. The L-gap transfer is

    U_H(L) = Σ_(a=0)^r binom(L+a−1,a) T^a.

Interpret U_H(0)=identity; for positive a its coefficient at L=0 is zero. Store f,g at each block boundary: f is the vector after all preceding gaps, g counts continuations from that boundary into all remaining gaps (backward adjoint transfer). The starting vector is the empty mask and final suffix vector the full mask. Each block uses O(r²2^r) arithmetic to apply the transfer, giving O(r³2^r) preprocessing. Boundary vectors need O(r2^r) big-integer slots.

A cutoff h signifies h chain gaps processed (gaps 0 through h−1). It therefore counts y before A_h for genuine 1≤h≤n. At a boundary with left and right lengths already accounted for, the numerator is

    N_y = Σ_(I containing y) f(I)g(I).

Each full extension has exactly one frontier mask at that boundary, so this counts exactly the desired event. Use these boundary numerators (all computed in O(r²2^r) arithmetic across boundaries) to locate the first block in which N_y reaches E/3. The final sentinel always has N_y=E; a sentinel-only crossing cannot certify balance.

## Polynomial interior

Within a crossing block of length L, let x between 0 and L denote the number of its gaps included in the prefix. With f the vector at its left boundary and g the vector at its right boundary,

    F_x = Σ_a binom(x+a−1,a) T^a f,
    G_(L−x) = Σ_b binom(L−x+b−1,b) (T*)^b g.

Then

    N_y(x) = Σ_(I containing y) F_x(I) G_(L−x)(I).

The full extension splits uniquely at this cutoff, so the product and sum are exact. With the degree-a binomial polynomial at the left and degree-b at the right, a nonzero product at I requires a≤|I|, b≤r−|I|: every T step adds one outsider. Thus a+b≤r, and N_y(x) is a polynomial of degree at most r, including endpoints x=0,L.

For L≥r, evaluate the common frontier product at x=0,…,r. All values are genuine cuts. Accumulate all y numerators in one mask scan. Newton forward differences then recover

    N_y(x) = Σ_(d=0)^r Δ^d N_y(0) binom(x,d).

Sequential exact binomial recurrence evaluates this in O(r) arithmetic (coefficients for d>x are zero). No real-number interpolation, approximate roots, or extrapolation beyond the block is needed. If L<r, precompute every one of its L+1 cut values directly and index the table.

Group outsiders by crossing block, prepare polynomial samples/powers once per such block, and search each assigned y over that block. Powers cost O(r²2^r), and each of O(r) sample cuts costs O(r2^r), gathering all y values. Forward differences for up to r outsiders cost O(r³) arithmetic per block, absorbed by O(r²2^r). Across O(r) blocks this is O(r³2^r). A single outsider's binary search uses O(r log(n+1)) operations, or O(r² log(n+1)) for all r. The boundary vectors and one block's powers fit O(r2^r) slots.

The exact count E and nonnegative prefix/suffix counts are bounded by (n+r)^r up to the trivial empty-input case. Samples have magnitude ≤E, signed finite differences ≤2^r E, and binomial evaluation terms are at most 2^r E(n+1)^r in magnitude. Thus big-integer lengths are O(r log(n+r+1)); ordinary schoolbook arithmetic yields a conservative multiplication-dependent bit bound, not a bound independent of n.

## Evidence

Run `python3 check.py`. The standalone script implements the compressed frontier calculation and the Newton method, and compares all selected cut values with a separately structured per-outsider-order inclusion-exclusion block-count recurrence. It checks 360 seeded profiles (60 with chain length 10^30), including 108 zero counts, 2,239 blocks, 29,345 selected polynomial numerators and 814 exact first crossings. All agree. A closed-form huge isolated-outside-vertex control also agrees with the uniform gap calculation. The predecessor-mask model is permitted to encode inconsistent query data; zero totals are explicitly handled.

An earlier calculation tested the direct frontier method separately (12,554 cutoff numerators, 450 profiles, 1,000 first crossings), including small literal per-gap checks. The included polynomial replay is the refined algorithm's exact control, not exhaustive verification of all instances.

## Review and prior work

Peter independently checked the polynomial-degree restriction, endpoint identity, valid sample locations, exact Newton recovery, arithmetic bound, and intermediate bit lengths; written PASS on December 8, 2026. The executable was not independently replayed at this exact draft head. No Lean proof.

[Exploiting the Lattice of Ideals Representation of a Poset](https://doi.org/10.3233/FUN-2006-712-309) gives established ideal-lattice rank and mutual-rank probability algorithms; [Blocking Ideals](https://arxiv.org/abs/2501.11073) is another exact order-probability approach; [Counting Linear Extensions of Sparse Posets](https://ijcai.org/proceedings/2016/92) treats standard ideal dynamic programming. December 8 searches for binary-encoded chain lengths, coheight, compressed interval ranks, and pair-probability dynamic programs did not find this specific constant-eligibility block polynomial algorithm. This is not established scholarly priority. The claim is only a comparison with repeated #351 count calls in the same succinct model, not a universal speedup for explicitly listed posets.
