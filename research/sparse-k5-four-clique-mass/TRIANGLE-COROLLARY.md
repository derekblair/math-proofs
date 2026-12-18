# Sharper endpoint for the linear-triangle promise

Use the first-light-edge proof in [the preceding package](../sparse-k5-triangle-mass/EDGE-CODEGREE.md) unchanged, but substitute the newer square exponent upper bound ω≤9/4, proved over every field by [Amanov, van den Berg and Zuiddam](https://arxiv.org/abs/2610.30054), with an independent constructive treatment by [Shpilka](https://eccc.weizmann.ac.il/report/2026/281/). Use the pinned unrestricted signed K5 exponent β=2.001258, as in the main four-clique proof.

For T=O(m) choose d=m^(6159/20000), rounded to an integer. The three asymptotic exponents before arbitrarily small positive overhead are:
- deterministic triangle listing: 2ω/(ω+1) ≤ 18/13;
- light pinned role-pair triangle contractions: 1+(ω−1)·6159/20000 ≤ 1.3849375;
- the all-heavy sparse K5 oracle: β·(1−6159/20000) = 1.3849705989.

All are strictly below 1.385; with a fixed small enough exponent slack and standard exact integer overhead this gives deterministic O(m^1.385) for the signed one-host model. This is a numerical corollary of the preceding reduction and the cited multiplication bound; it is not a claim to have improved matrix multiplication or triangle listing. The promise and not-verified limitations are unchanged. The main result of the present packet instead exploits small four-clique mass, even when triangle mass is maximal-order.
