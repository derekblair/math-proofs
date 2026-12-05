# Nearly identical and nearly uniform bottom weights still permit the reduction

This strengthens [the local common-order reduction](LocalCoorder.md) without changing the number of variables or the exponent of its overhead. The top is still an arbitrary signed threshold; the promise concerns **every bottom coefficient of every bottom gate**, including the two selector gates.

Fix any positive integer precision parameter D. Retain the separating positive weights w and bound R=sum(w) from the base reduction, but use v_i=C+w_i, where C=2D(R+1). Its scalar key is C|x|+w·x. Because C>R, an equality of new keys implies equality of Hamming weights and of the old keys. In particular the new key still separates every distinct pair at distance at most k. Different Hamming weights are totally ordered independent of the perturbation.

Run the same lift with key v·x and L=2W+1. Enumerate only Cj+s for integers 0≤j≤n and 0≤s≤R, rather than traversing the entire expanded numerical span. There are exactly (n+1)(R+1) candidate keys, no duplication, and all actual keys occur. Empty keys count zero. Thus the factor C does not affect the oracle count. It adds only O(log D) to the relevant input bit lengths.

All shifted coefficients equal LC+(Lw_i+a_{ji}). Scale both selector flags by L, multiplying their weights and thresholds by L and leaving their activation unchanged. They then have coefficients LC+Lw_i. For every coefficient b of either kind,

$$
|b-LC| \le LR+W \le L(R+1) \le LC/D .
$$

In particular an exact solver for instances with all bottom weights in a relative 1/D window around a single explicit positive number would solve the same unrestricted problem with the same exponent loss, given polynomial bit length log D. It remains true for D=2^(n²); no rounding or unit-cost arbitrary-precision assumption is used. This is about exact answers, not approximating acceptance probability, and says nothing against algorithms with genuinely bounded integer weights or conditions on the thresholds or margins. Uniformly rounding the coefficients to one value loses the original computation on the active fiber.

Lean checks common-offset separation and signed uniform error inequality. The BigInt replay independently uses D=2^192, tests 64 cases, 668 coefficient bounds, 95,264 close-pair orderings, and 1,493,216 exact evaluations across 15,057 candidate keys. The printed theorem is a written complexity reduction, not an end-to-end Lean result.

See also [Chen, Oliveira and Servedio, addition versus counting for shallow monotone circuits](https://arxiv.org/abs/1508.03061) for the distinct majority-vs-weighted-threshold circuit size question. Indexed search checked that background; actual Google verification remains unavailable and no novelty claim is made.
