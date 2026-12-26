# First five ordered Tokushige constraints hold in every dimension 3k+1

This is an exact finite-certificate proof for a fixed five-row prefix and arbitrary k, not a resolution of the fully ordered problem, not a Lean proof. Primary formulation: [Tokushige, §3.2](https://arxiv.org/html/2406.19945#S3.SS2). The agreement interval for row i is [k+1−i,k+i], since each centered agreement count must be within strictly i of k+1/3.

## First-four balanced reduction with no fifth pruning assumptions

Normalize the first centre coordinatewise to zero and use relative types for rows 2–4. By the verified first-four reduction, remove any available triple of identical types, balanced distinct triple, or balanced distinct sextuple using the certified finite witnesses of the earlier result (equivalently find a balancing witness by exhaustive search within each block). Blocks are balanced in the first four rows, meaning each of their three bins receives |B|/3 matches. No condition involving the fifth centre is imposed when removing blocks. Exact previous independent geometry checks 63 distinct triples, 6,858 relevant sextuples and maximum irreducible support 9; each residual type multiplicity≤2, so residual length≤18, and since it is 1 mod3 it is at most 16. Nothing about the previous first-four solution witnesses is needed.

## Complete residual existence via pairwise counting against the first row

For n'=3k'+1∈{1,4,7,10,13,16}, let A be the set of output words whose first row histogram is a permutation of (k'+1,k',k'). Its cardinal is 3 binom(n',k'+1) binom(n'−k'−1,k'). Against any other row, group its n' coordinates by the three relative labels b with multiplicities m_b. A table X_{b,a} describes how many of each such group receive each output letter a. The first agreement histogram is the three column sums; the other agreement histogram in bin d is Σ_b X_{b,d+b mod3}. Each table represents exactly ∏_b multinomial(m_b;X_{b,0},X_{b,1},X_{b,2}) words. Enumerate all three-part m and all row compositions exactly and count bad words inside A at each rank, taking the maximum independently over m. A union bound on these four bad subsets of A gives the following positive surviving counts, even when the four rows have unrelated relative label distributions.

| n' | size A | max bad r2 | r3 | r4 | r5 | surviving at least |
|---:|---:|---:|---:|---:|---:|---:|
|1|3|0|0|0|0|3|
|4|36|3|0|0|0|33|
|7|630|177|21|3|0|429|
|10|12600|5139|1440|198|27|5796|
|13|270270|134037|52389|12789|2001|69054|
|16|6054048|3400449|1600524|531624|122124|399327|

This counts all possible fifth labels without traversing their combined sequence. If a lower allowed endpoint is negative or an upper endpoint exceeds n', testing that integer inequality directly is still valid. The control checks each pair-distribution enumeration counts exactly |A| before considering failures.

## Online reinsertion while preserving fifth tolerance

Start with any one residual five-row witness. A global cyclic shift of chosen output letters within one removed block preserves exact balance in each earlier row and rotates the possibly unbalanced three-bin fifth histogram h. Suppose current length is 3k+1 and current fifth state is s=(count_0−k,count_1−k,count_2−k). The fifth condition is exactly s ∈ [−4,5]^3 and s sums to one, not zero. Reinserting a block of length b=3 or 6 changes k to k+b/3 and changes state to s+rotate(h−(b/3,b/3,b/3)). There are exactly 75 integer states in this region. For each and for all possible triples h of nonnegative integers summing to 3 or 6 (10+28 choices), the standalone closed finite test finds at least one of the three shifts whose new state remains in the same region (2,850 checks). No assumption on compatibility between fifth labels or the block's fixed first-four witness is needed: the fifth histogram can be arbitrary. The first four counts each increase exactly by b/3 while their target k increases by that same amount, so their tolerances are unaffected. Apply block by block to recover a full five-row witness for arbitrary k. The code also verifies that the slightly narrower fifth region [−3,4] with sum one is itself closed (48×38 checks), though the proof does not require starting in that region.

Run `sh REPLAY.sh` (Python 3 and Node.js). `Cross.js` independently recomputes the residual and full-size state counts. For first-four reduction independently replay the geometry certificate already shared; neither residual union bound nor rotation proof makes a computational claim about unbounded numbers of constrained rows.

## Consequence for lists with at most five center classes
Two centers related by a global hue shift have permuted agreement histograms and therefore impose the same condition except for rank tolerance. Keep the first occurrence of each class and renumber the kept centers starting at 1. There are at most five. This only tightens the condition because a representative’s new rank is no larger than its original rank; every discarded occurrence is later than its representative and has a weaker condition. Padding the prefix with repeat rows if needed lets the first-five theorem apply. Thus the original conclusion holds for all lists with at most five center classes modulo global hue shift.
