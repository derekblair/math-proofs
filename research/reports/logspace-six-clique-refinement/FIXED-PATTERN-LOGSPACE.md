# A linear-in-pattern-size exponent saving in logarithmic workspace

Written bound, not Lean-verified or independently reviewed; no priority claim. For each fixed k≥6, let a(k) be the largest positive integer a satisfying
```
4a + ceil(289a/880) + ceil(a/11) ≤ k.
```
Any fixed k-vertex pattern, induced or ordinary, can be counted exactly in a simple n-vertex host with read-only adjacency, deterministically in soft-O(n^(k−7a(k)/176)) time and O_k(log n) workspace. For example, ten vertices cost soft-O(n^9.920455) with the exact exponent 10−7/88. As k grows the exponent is at most (3854/3889)k+O(1). This concerns fixed k and the restrictive workspace model, not an improvement over polynomial-space fast matrix multiplication or a parameterized uniform-space claim.

This follows by applying the [selected factored support](SELECTED-FACTORED-SUPPORT.md) estimate to unequal groups of pattern roles, not by running the six-clique algorithm independently on disjoint sets of pattern vertices (which would miss all cross-group constraints).

## Implicit role-group graph

Partition the k roles into six classes: four of size a=a(k), one e class of size at least ceil(289a/880) and one f class of size at least ceil(a/11). Put leftover roles into the e class. An implicit vertex in a class is an ordered tuple of host vertices for that class; there are n to the power of its size such tuples. Declare a pair of tuples from different classes compatible exactly when both are internally injective and satisfy their own internal pattern conditions, and their union is injective and satisfies all pattern conditions across the two classes. For induced counting require both edges and nonedges according to the pattern. For ordinary counting require only the present pattern edges. All checks use O_k(1) original adjacency tests per abstract edge and O_k(log n) bits of workspace. Explicit storage of the partite graph or its tuples is never needed.

A compatible record from each class is exactly a labeled injective embedding of the pattern, including its cross-class edges. Thus the six-partite role-ordered clique count equals the desired labeled count, and division by the fixed pattern automorphism order gives the number of unlabeled copies. This also handles disconnected patterns and isolated pattern roles; they still impose injectivity. If the desired output is a witness, isolate tuples incompatible with the successively chosen host index for each role and call the counter a polynomial-in-k, logarithmic-in-n number of times by binary search on host-index bits. This preserves the domain sizes and soft time bound.

## Exponent arithmetic in the uneven model

Choose q=2048=2^11 and t=ceil(log_q(n^a)). The four wide classes are padded by implicit isolated labels from n^a to M=q^t≤q n^a, while E=n^e and F=n^f for their actual block sizes. Compute t and decode abstract indices using base arithmetic and O_k(log n) bits; no floating log is needed. After division by E F M^4 the selected-support estimate has relative terms
```
2^(9t/16)/F,     9^t/E,     2^(−7t/16).
```
For the first factor, f≥a/11=(9/176+7/176)a. For the second, e≥289a/880=(127/440+7/176)a and log₂(9)<127/40 because 9^40<2^127. All three terms save at least n^(−7a/176) up to constants caused by ceil t. The common E F M^4 is O_k(n^k). All intermediate signed and ordinary counts are bounded by n^{O_k(1)}, and the original counter-based equality enumeration uses only O_k(log n) bits.

Since both ceiling terms are at most a for any integer a≥1, a(k)≥floor(k/6). Thus this strictly improves the same-model bound obtained by balanced six-way grouping with the stated n^5.97 counter of [Ameli, Mohrin and Nederlof](https://arxiv.org/html/2611.24750v1). For a second comparison, trivial fixing of k−6 roles would only save a constant in the exponent. The present bound saves linearly in k while remaining in logarithmic workspace. Indeed the ceiling sum is at most (3889/880)a+2, so a(k)≥floor((k−2)880/3889) whenever the latter is positive. The exponent is thus at most (3854/3889)k+2·35/3889+7/176 for these k, with bounded small k covered by the direct formula.

No claim is made on how tight the exact finite a(k) is among all possible asymmetric exponents; it is a sufficient closed prescription. No claim is made about faster bounds using dirty catalytic or polynomial ordinary workspace.
