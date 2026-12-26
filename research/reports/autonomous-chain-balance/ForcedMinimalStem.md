# A forced minority-free stem has a sharp rank budget

Let b be a minimal element of a finite poset P and let α=P(b is first) in a uniform linear extension. Assume α<1/3. Let I be the induced ideal of elements not greater than or equal to b. Successively delete the unique current minimum of I until I is exhausted or the remainder has at least two minima. Call the deleted sequence a₁,…,a_k the forced stem.

**Theorem.** Either some (a_i,b) is a 1/3-balanced pair, or the stem ends by branching and
```
(1−α)^k > 2/3.
```
In particular, if I is a chain and nonempty, a balanced pair touching b exists, regardless of the width of elements above b. If P has exactly two minima and at most one private successor is released when the majority minimum is removed, a balanced pair exists for 1−sqrt(2/3)≤α<1/3. Equivalently, at width three in that range, a hypothetical counterexample with exactly two minima must release *two* successors immediately on deleting the majority minimum. This consequence is outside the separator setup.

## Proof

Before b appears, predecessors involving b block every vertex outside I. Thus whenever b has not appeared by position i≤k, the first i vertices are precisely a₁,…,a_i. Conversely if a_i appears before b, that prefix must have occurred: prior to b the only allowed first i non-b vertices are the forced ones, in order. It follows that
```
P(a_i<b) = S(i) := P(rank(b)>i).
```
Successive stem vertices form a chain: a_{i+1} was unavailable before removal of a_i but is now minimal in I, so a_i is a predecessor.

For minimal b, the rank counts are nonincreasing: in any extension where b occupies the j+1 position its immediate predecessor is incomparable to b, so swapping those two is a valid injection into extensions where b occupies position j. Hence every drop S(i−1)−S(i) is at most α<1/3. Starting from S(0)=1, at the first i≤k with S(i)≤2/3 we still have S(i)>1/3, proving balance. If no such i exists, S(k)>2/3. Exhaustion of I would mean all extensions in that tail must have b next, so S(k)≤α, contradiction.

Stanley's log-concavity of rank counts gives the geometric envelope S(i)≤(1−α)^i: rank masses have an interval of positive support, and their ratio of consecutive masses decreases. Thus the sum of a tail divided by its first term decreases as the tail starts later, and the corresponding hazard grows from α. Iterating the bound on the tail ratios gives the envelope and the asserted stem-length budget.

For the two-minimum consequence, the first minority-free vertex is the other minimum a₁. If there is no private successor after it, I is exhausted and there must be a balanced stem pair. If there is one, k≥2, so S(2)≤(1−α)²≤2/3, while S(2)≥1−2α>1/3. Therefore (a₂,b) itself is balanced. At width three, with b still among the remaining minima, any branching immediately after a₁ releases at most two others. The result does not assert that a balanced pair from P−a₁ always survives the reinsertion tilt.

## Verification

The Lean file checks the integer crossing and exhaustion deductions and an exact five-element numerical fixture. It does not formalize Stanley's theorem or the whole poset argument. The independent prefix DP checks every rank tail and verifies 1,927 literal balanced pairs on 3,354 small posets with α<1/3 (including deterministic random checks for larger orders). For context see [Chan–Pak's survey, Theorem 9.1 and its proof references](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf) and [the current general balance bound](https://arxiv.org/abs/2609.30888). No novelty or full solution claim.
