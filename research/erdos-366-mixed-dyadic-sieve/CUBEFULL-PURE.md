# Perfect-cube slice of consecutive cubefull numbers

This isolates a strict slice of the two-cubefull variant of [Erdős #366](https://www.erdosproblems.com/366): at least one endpoint is an exact positive cube. Either orientation is checked. This is not the mixed squarefull/cubefull question and does not cover pairs where neither endpoint is a cube.

## Reduction and bit bound

Let c≥2. Write c³−1=(c−1)(c²+c+1) and c³+1=(c+1)(c²−c+1). Put u=c−1 or c+1 respectively, and let v be the corresponding quadratic factor. Because v is congruent to 3 modulo u, no prime but 3 divides both. If 3 divides u then v≡3 (mod 9) by substitution; otherwise 3 does not divide v. The product is cubefull exactly when the part of u prime to 3 is cubefull, the part of v prime to 3 is cubefull, and the valuation of u at 3 is zero or at least two. A valuation of one in u gives exactly two in the product and is forbidden.

For X bounding both endpoints, set U=floor(X^(1/3)). Enumerate u≤U+1 as 3^j a³b⁴d⁵, with j=0 or j≥2, a,b,d prime to 3, and b,d squarefree and coprime to each other. The form is unique, with b,d determined by exponent residue modulo 3; a can share their primes. Summing over j,b,d bounds the number of u by O(U^(1/3)): after the bound on a the three remaining factors are the convergent series in 3^(−j/3), b^(−4/3), and d^(−5/3). Test only the possibilities c=u±1 with the correct orientation and both endpoints within X. Prime-square crossing up to (U+1)^(1/4) verifies the squarefree coefficients.

Every prime in the quadratic factor after stripping 3 is 1 modulo 3. Indeed its root gives a nontrivial cube root of unity modulo that prime (using −c rather than c for c²−c+1). The candidate quotients are at most U²+U+1. Apply the exact batched primorial criterion from [BATCH.md](BATCH.md) with threshold C=floor((U²+U+1)^(1/7))+1. Remove primes ≤C from the permitted residue class after checking every observed valuation is at least three. The rough cofactor has at most six prime factors with multiplicity; it is cubefull precisely when it is 1 or a perfect power of exponent at least three. Two distinct cubefull prime factors would each have exponent exactly three. Thus this tests every candidate without factoring the rough part. The prime product and one batch use soft-O(U^(2/7)) working bits; batch costs are near-linear with fast integer arithmetic. Enumerating the smaller linear factors and testing their quotients takes soft-O(U^(1/3)) bit time. In terms of X the bounds are soft-O(X^(1/9)) time and soft-O(X^(2/21)) working bits. The JavaScript code is an exact BigInt reference, not a measured implementation of the fast-arithmetic bounds.

The factor-first idea for the **squarefull** neighbor, including the corresponding forward and reverse pure-cube searches, already appears in [PR #139](https://github.com/derekblair/math-proofs/pull/139). This packet changes the neighbor threshold, derives the stricter valuation rule at 3, and verifies the two-cubefull slice independently; it does not claim the earlier reduction as new.

## No such pair through 10^54

Run `node cubefull_pure.js` for 64 literal valuation-sieve controls of orientation, candidate count, and answer. The independent C++ implementation enumerates eligible integers by sorted prime powers instead of the canonical b,d factors, and trial-divides the quadratic cofactors rather than taking batch remainders. It uses an exact integer bound with c≤10^t; at c=10^t it excludes c³+1, as required.

```sh
g++ -O3 -Wall -Wextra -Werror cubefull_pure_independent.cc -o cubefull_pure_independent
./cubefull_pure_independent 18
node cubefull_pure.js "$(python -c 'print(10**54)')" 8192
```

Both implementations completed the full X=10^54 run. They independently tested 5,516,758 candidates in each direction with zero matches. Both also match the nested cutoff X=10^45 with 535,450 candidates in each direction and no matches. This is bounded, not an unbounded exclusion or a Lean-verified result.
