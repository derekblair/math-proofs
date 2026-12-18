# Exact restrictions at the largest remaining minimum cut sizes

These are structural constraints on the 39-, 41-, and 43-point branches of the weight-136, rank-eight reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), not a solution or a Lean result. The distance parameter is 158. The arguments use a Boolean weight digit, extending [the 43-point upper bound](RANK-EIGHT-D158-FORTY-THREE-POINTS-MINIMUM-AT-MOST-SEVENTEEN.md).

For a set S of m distinct points of affine rank eight, let E be the even subcode of the affine evaluation code. There are 256 words in E. Write z=1 if the XOR of S belongs to S and z=0 otherwise. This is exactly the number of zero coordinates on E: even affine forms have value zero at the XOR of S. Denote the weight of a word by e. The moments from the linked proof give

- Σ e = 128(m−z);
- Σ (m−2e)^2 = 256m.

For a Boolean function in eight variables given by a nonzero polynomial of degree at most four, the number of nonzero values is at least sixteen. In particular this applies to the binary digit b₂(e)=binom(e,4) mod 2 and to its XOR with b₁(e)=binom(e,2) mod 2.

**39 points, minimum cut at least 16.** The possible nonzero weights in E are 16, 18, 20 and 22. On these weights (39−2e)^2=113−4e−32(b₂(e) xor b₁(e)). If p counts the weights 18 and 20, summing this identity over the 255 nonzero words gives p=12+16z. The degree bound rules out p=12. Therefore **the XOR of the spectrum is one of its points**, and p=28. The second moment also excludes minimum cut at least 17: then only weights 18, 20 and 22 are possible, giving a centered square at most 25 on the 255 nonzero words, too small.

**41 points, minimum cut at least 16.** The possible nonzero weights in E are 16, 18, 20, 22 and 24. On these weights (41−2e)^2=4e−47−32b₂(e)+64·1_{e=16}. If A counts cuts of size 16 and p counts weights 20 and 22, this gives p=6−16z+2A. Thus **at least five cuts have size 16**, and, if z=1, exactly five or at least thirteen do. Taking A=0 also independently excludes minimum cut at least 17 for these affine spectra.

**43 points, minimum cut at least 17.** The extra nonzero weight allowed in E besides 18, 20, 22 and 24 is 26. The identity of the linked proof adds +64·1_{e=26}. If A counts cuts of size 17 and p counts weights 20 and 22, this gives p=16z−10+2A. Thus **at least five cuts have size 17**, and, if z=0, exactly five or at least thirteen do.

Each cut direction contributes one word to E because m is odd. None of the bounds above uses a choice of spectral signs or any local correction enumerator. They can constrain the global geometry of surviving cuts before exact opposite-side checks.
