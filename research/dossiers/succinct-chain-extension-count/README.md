# Exact extension counting for a succinct chain with r outsiders

**Status:** written algorithm and exact author checks, draft. This is a comparison with the explicit per-gap DP on the same input model, not a claim of the fastest general poset algorithm, practical latency, first priority, or Lean verification.

## Input and claim

A chain A of length n is encoded by its binary length, not by listing all n vertices. The r outsiders form a poset Q encoded by predecessor masks. For each outsider x its permitted A-gap is an integer interval [l_x,u_x] in [0,n], where g_x is the number of A-elements before x. For a poset on A∪Q, the interval comes from the chain predecessors and successors. We count exactly all extensions respecting these data. The computation may also be used on incompatible data or narrowed query intervals, yielding zero if no extension exists.

For r≥1, the algorithm uses O(r³2^r) arithmetic operations plus sorting O(r) binary endpoints and O(2^r) big-integer slots. The explicit per-gap recurrence takes O((n+1)r2^r) arithmetic operations. The improvement is in the succinct long-chain regime, where n is not itself an input-length lower bound. It says nothing about converting a listed poset to this representation. The r=0 case has one extension.

## Block transfer

A complete extension is uniquely an outsider ordering respecting Q and a weakly increasing tuple of outsider gaps respecting each allowed interval. The r interval starts and r ends-plus-one, together with 0 and n+1, partition the n+1 gaps into at most 2r+1 consecutive runs of the same allowed set H.

A prefix vector f indexed by masks I records partial counts after the earlier runs. Initially f(∅)=1. Only ideals are reached. Define the linear operator T_H by adding one outsider j∈H not in I, with all its predecessors already in I, to I. Every application adds one outsider; T_H^(r+1)=0. A one-gap transfer is I+T_H+…+T_H^r because a gap may hold an ordered list of any length. If a run has L gaps, the coefficient of T_H^d in the product of the L identical transfers is the number of weak compositions of d into L parts:

    transfer(H,L) f = Σ_{d=0}^r binom(L+d−1,d) · T_H^d f.

This counts one ordered chain of d mask additions for each composition that assigns the ordered outsiders to the run's gaps. It is valid even if the individual outsiders' eligibility changes later: placements outside their own run constraints are never introduced, and a partial count that omits an expired outsider cannot reach the all-placed mask. The answer is the final vector at the full outsider mask.

Each T_H application uses at most r·2^r edge additions; computing and summing at most r powers uses O(r²2^r) operations per run, for O(r³2^r) overall. Each coefficient is obtained by exact recurrence c_d=c_(d−1)(L+d−1)/d. Only three or four vectors are needed, totaling O(2^r) big-integer slots (not O(2^r) bits). Counts and coefficient products fit in O(r log(n+r+1)) bits: even unrestricted placements of up to r labeled outsiders in n+1 gaps have at most (n+r)^r distinct words, and all arithmetic terms are nonnegative. The bit running time still depends on the bit lengths and multiplication costs.

## Pair queries

For outsider x preceding A_j, intersect x’s upper gap with j−1. For outsider x preceding outsider y, add x to y’s predecessor mask. This is a counting constraint; no transitive recomputation is needed because following the allowed mask transitions enforces all precedence paths. Cycles yield zero. Thus the method counts exact pair numerators and common denominators. Given the total E, for each outsider one can find the first chain probability crossing E/3 with a binary search over A positions and check whether its numerator is ≤2E/3. A simple exact balance search uses O(r²+r log(n+1)) count calls including all outsider pairs. This is an instance algorithm, not a proof that a balanced pair always exists.

## Author evidence and replay

    node chain-count.cjs

* 4,329 exact checks on seeded instances, including comparisons to explicit per-gap DP, clipped intervals, mutually exclusive outsider orders, and infeasible instances (432 zero totals).
* A chain of length 10^30 with eight disjoint outsiders as a set (the outsiders have internal order constraints, but none to A) needed one block. Its 239-digit count agrees with the disjoint-union formula e(Q)·binom(n+r,r).
* One illustrative compressed input, n=10,000 and r=8: both algorithms return 555768082986008838063784643770. Block method: 15 blocks and 2,039 executed one-outsider edge additions; explicit DP: 921,418 such additions. This metric is not elapsed time or a count of all operations; the compressed method also performs vector scans and coefficient multiplication.
* Replay source SHA-256 6e66e0712ebcec5b500036e55465c0ecca1b9e7b852e36fb612a0970d874f81b; log SHA-256 c3226bcfb77f26a22ec4a32ea487fb16cfbfddf721d8c3beb19977735bc38470. Prototype caps r at 20 to keep mask arithmetic/arrays manageable; the proof has no such cap. No independent source execution or appropriate Neon session was verified.

## Related work

The named baseline is the standard ideal/upset DP specialized to the chain-plus-outsider input (cf. [Counting Linear Extensions of Sparse Posets](https://ijcai.org/proceedings/2016/92)). Standard [fast subset convolution](https://arxiv.org/abs/cs/0611101) is another route per block: if I⊆J are ideals, the transition coefficient is e(Q[J−I]) times the same binomial coefficient, provided J−I⊆H. This draft uses sparse powers instead of rank transforms. [General sub-2^n counting](https://arxiv.org/abs/2608.19505) and [treewidth parameterizations](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2016.39) concern different input or parameter regimes. The December 8 bounded search using “linear extensions,” “subset convolution,” “coheight,” and compressed chain gap/block terminology did not identify an exact same complexity result on this input; this is not established novelty. No claim is made against algorithms not benchmarked or named here.
