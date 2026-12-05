# Quantitative high-deletion / repeat-channel bridge

Scope: exact information-theoretic derivation (not machine formalized), with small exact combinatorial controls. This does not improve the best demonstrated numerical high-deletion slope.

## Primary baseline

- [Papailiopoulos, 2609.19412v1](https://arxiv.org/html/2609.19412v1), especially §§9.7, 11, 14.3 and Corollary 9.8. The 0.0095 target bounds the midpoint radius, not full enclosure width (width <0.019); the largest width occurs on [0.521,0.5215].
- [Official exact cell CSV](https://raw.githubusercontent.com/anadim/binary-deletion-channel-capacity/main/data/cells.csv), row 4931: for d∈[0.9,1], high-deletion slope bounded between 125150570101/1000000000000 and 166324057/750000000 (approximately 0.125150570101 and 0.221765409333). These are original recorded exact endpoints, not an independent rerun of the paper's GPU leaves.
- [Soysal, 2609.13351v1](https://arxiv.org/html/2609.13351v1): Lean-certified 1/4 slope upper bound for d≥13/20, not the strongest demonstrated high-deletion slope after the Papailiopoulos enclosure.
- [Khodaiemehr–Feng–Duman, 2609.24908v2](https://arxiv.org/html/2609.24908v2), Tables II/IV: d=.9 pointwise lower bound .01322, better than Papailiopoulos's .012928 Table 1 at this point. A pointwise normalized lower bound does not bound the limiting slope from below.
- [Dalai, arXiv:1004.0400](https://arxiv.org/abs/1004.0400): existence and infimum characterization of the high-deletion slope. [Mitzenmacher–Drinea's original PRC paper](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2006b.pdf) and Papailiopoulos Lemma 9.6 give the direction C_PRC(λ)/λ≤L. [Cheraghchi–Ribeiro survey](https://arxiv.org/html/1910.07199v2), Eq. (33) states the same one-sided inequality. No broad novelty or priority conclusion from the initial search.

## General comparison

Write C_D(1−p) for deletion capacity at retention p∈(0,1]. Let R be an iid repeat-count law on the nonnegative integers with P[R>0]=p and finite mean μ. Define a=μ−p, b=p/(2−p), and F(a,b)=(a+b)h₂(a/(a+b)), continuous on the closed nonnegative quadrant. Then
```
0 ≤ C_D(1−p) − C_R ≤ F(a,b).
```
Precisely, for each n and each input law on {0,1}^n the unnormalized mutual-information loss is between zero and log₂(n+1)+n F(a,b+1/n). The capacity statement follows by taking the finite-block capacity maxima and their normalized information-capacity limits for these synchronization channels (finite mean, independent repetitions).

Couple the channels by iid counts R_i: Y retains one bit for every positive R_i, and Z repeats that bit R_i times. Conditional on Y the positive counts of successful sites are independent copies of R|R>0, so X→Y→Z. Therefore the mutual-information loss is I(X;Y|Z)≤H(Y|Z).

Write K=|Y|, M=|Z|, and B the number of runs, unchanged by replacing each surviving bit by positive copies. Given Z and K, for B>0 every possible Y has the same run-value pattern and B run lengths, each constrained between 1 and the corresponding Z run length. Subtract the Y run lengths from the Z run lengths. A nonnegative B-vector of sum D=M−K determines Y; ignoring upper bounds on its coordinates leaves at most binom(D+B−1,B−1) possibilities. For B=0 there is only the empty sequence. Entropy is bounded by log of this count, which is at most F(D,B) by inclusion into binom(D+B,B) and the elementary binomial entropy inequality. Since K≤n,
H(Y|Z)≤log₂(n+1)+E F(D,B)≤log₂(n+1)+n F(a,b+1/n).
Here F is concave as a perspective of binary entropy, nondecreasing in both coordinates, and homogeneous of degree 1; E D=n(μ−p). The needed E B≤1+np/(2−p) is exact up to its boundary term, as follows.

## Finite run maximizer

For a deterministic word x and r=1−p, E B=1−r^n plus the sum of p²r^(d−1) over unequal-bit pairs at gap d: the pair becomes adjacent iff both survive and every intervening position is deleted. For 0≤r<1, the identity
```
r^(d−1) = Σ_{m=d+1}^∞ (m−d)(1−r)^2 r^(m−2)
```
follows from the geometric derivative; for r=0 use 0^0=1. A gap-d pair is in exactly m−d intervals of m consecutive integers. Intersect each interval with [n]; the number of unequal-bit pairs in that clique is #zeros×#ones, maximized by an alternating word simultaneously for all intervals. Nonnegative summation thus proves that every alternating word exactly maximizes the expectation, with value
```
1−r^n+p² Σ_{odd d<n}(n−d)r^(d−1) ≤ 1+np/(2−p).
```
The geometric sum also shows the bound's linear coefficient is attained asymptotically. Conditioning on deterministic inputs makes the bound valid for every input law, not solely a stationary source.

## Poisson high-deletion consequence

Let L=lim_{p↓0}C_D(1−p)/p=inf_{p>0}C_D(1−p)/p. With μ=λ=−ln(1−p), let Δ=F(λ−p,p/(2−p)). The Mitzenmacher–Drinea one-sided comparison and the above bound imply
```
C_PRC(λ)/λ ≤ L ≤ C_D(1−p)/p,
0 ≤ C_D(1−p)/p−L ≤ (λ/p−1)L+Δ/p,
0 ≤ L−C_PRC(λ)/λ ≤ (1−p/λ)L+Δ/λ.
```
The first bound on the difference uses C_D≤C_PRC+Δ≤λL+Δ, the second C_PRC≥C_D−Δ≥pL−Δ. In particular both normalized capacities approach L with a uniform O(p log(1/p)) modulus and L=sup_{λ>0} C_PRC(λ)/λ. For explicit constants at p≤1/2, a≤p² and b≤2p/3, and F(a,b)≤a log₂(e(1+b/a)), hence Δ/p≤p log₂(e(1+2/(3p))). This quantifies a reformulation, not an improved numerical L or an O(p) theorem: for an O(p) modulus the current argument would need to use the cancellation in I(X;Y|Z)=H(Y|Z)−H(Y|X,Z), or a different comparison.

## Exact sanity checks

Independent exhaustive mask enumeration: n=1…8, p∈{1/5,1/3,1/2,2/3,4/5,1}, all binary inputs. Compare exact integer-scaled expectation with independent gap formula and exact alternating maximum: 48 choices of (n,p), 3,060 words, 2,964 strict alternatives. Independent capped composition recursion compared against stars-and-bars bound: 10,922 choices of observed run lengths/count (B≤5; every observed run length 1…4). These finite controls support the combinatorial identities, not a numerical capacity result or Lean proof.