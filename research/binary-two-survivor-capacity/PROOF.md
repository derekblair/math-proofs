# The exact binary two-survivor channel

This is the fixed-count auxiliary channel of [Fertonani–Duman](https://arxiv.org/abs/0810.0785) and [Dalai](https://arxiv.org/abs/1004.0400), not the i.i.d. deletion channel. Given n≥2 bits, choose an unordered pair of distinct input positions uniformly, and report their two bits in increasing index order. The total capacity of one use (not per input bit) is exactly
```
C_{n,2}=log₂[2(1+2^(−R))],
R=H(u,v,s)/s,
j=floor(n/2), N=binom(n,2),
u=binom(n−j,2)/N, v=binom(j,2)/N, s=j(n−j)/N.
```
An optimal input has support of size at most four: the two constant words and a balanced word with exactly one switch and its complement. No iteration or numerical maximization is needed. For n=2 this gives 2 bits (identity channel). The limit as n→∞ is log₂(9/4), not a statement about the unrestricted deletion capacity. The initial primary search did not locate this exact diagnosis in the cited works; no priority claim.

## Exact optimization via an output distribution

For any input with j ones, the masses of 00 and 11 are fixed at u_j and v_j as above. The two cross orientations split total mass s_j. Their combined entropy is minimized if all this mass is in one orientation; such a row is realized by sorting the word. The split-dependent entropy is s_j h₂(t/s_j)≥0. Let R_* = min_{1≤j<n} H(u_j,v_j,s_j)/s_j. For output order (00,01,10,11), put Q=(a,b,b,a), a/b=2^R_*, 2(a+b)=1. For any row P,
```
D(P||Q)=−log₂ a−H(P)+R_* s_j ≤ −log₂ a.
```
For constant inputs take s_j=0. The information-radius bound follows directly from E_X D(P_X||Q)=I(X;Y)+D(P_Y||Q).

Take a minimizing j, use the sorted word and its complement with total mass w=2b/s_j split equally, and use the two constants equally with total mass 1−w. To see w≤1, H(u,v,s)≥h₂(s), so 2^(−R_*)≤2^(−h₂(s)/s)=s(1−s)^((1−s)/s)≤s, with the natural endpoint value at s=1. Then 2b=2^(−R_*)/(1+2^(−R_*))≤s. The resulting marginal is exactly Q: symmetry makes both cross probabilities b and both diagonal probabilities a. Every supported row attains the KL bound, so I=−log₂a. This argument also proves an O(n) exact scalar formula before identifying the minimizer.

## Why a balanced count minimizes the ratio

Use natural logs during differentiation. Write counts a=n−b≥b (these are NOT the preceding output probabilities a,b). The entropy per cross mass, in nats, can be written
```
G(a)=(1+x+y)ln(1+x+y)−x ln x−y ln y,
x=(a−1)/(2b), y=(b−1)/(2a).
```
For a,b>1 define f(t)=t² ln[n(n−1)/(t(t−1))]. Since x'=(n−1)/(2b²), y'=−(n−1)/(2a²), differentiating shows that G'(a) has the sign of f(a)−f(b). For t>1 both t² ln t and t² ln(t−1) have strictly positive third derivative: they are 2/t and 2[(t−1)²−(t−1)+1]/(t−1)³, respectively. Therefore f'' is decreasing. It follows that g(b)=f(n−b)−f(b) is concave for 2≤b≤n/2, since g''(b)=f''(n−b)−f''(b)≤0. At b=n/2, g=0. At b=2 and n≥8, use ln(1+z)≥z/(1+z) to get
```
g(2) ≥ 4(n−2)²/n − 8 ln n + 4 ln 2 > 0.
```
The final expression is positive at n=8 (18−20 ln2>0, since e^(3/4)>1+3/4+(3/4)^2/2>2), and its derivative 4(1−4/n²)−8/n is positive for n≥8. Thus g≥0 on the interval, so G is minimized at the most balanced integer a,b with b≥2.

If b=1, s=2/n and H=h₂(s). For n≥8, h₂(2/n)/(2/n)≥h₂(1/4)/(1/4)=log₂(256/27)>3. Here h₂(s)/s decreases by differentiation. For the balanced count, s≥1/2 and H≤h₂(s)+(1−s)≤2−s, so H/s≤3. Thus b=1 cannot improve the minimum. The finite cases n=2…7 compare exactly by positive integer powers: writing U,V,S for the integer binomial counts and N=U+V+S, the quantity to minimize is log₂[N^N/(U^U V^V S^S)]/S, with 0^0=1. The included control performs all comparisons, not just the small ones. No interval numerics enter the proof.

## Limit and further scope

The balanced triple tends to (1/4,1/4,1/2); therefore R→3 and C_{n,2}→log₂(9/4). This convergence is O(1/n) directly: the triple differs from its limit by O(1/n), remains in a compact interior region for n≥4, and the closed-form objective is smooth there. In the separate continuum model of two iid uniform sample times sorted on [0,1], an arbitrary measurable binary signal of duty q has P00=(1−q)²,P11=q² and total cross mass 2q(1−q). A monotone threshold coalesces this mass, and the output dual Q=(4/9,1/18,1/18,4/9) proves the same capacity as the limit. For a coalesced row the divergence is log₂(9/4)−2h₂(q)+8q(1−q)≤log₂(9/4). The standard binary entropy inequality h₂(q)≥4q(1−q) follows by setting x=1−2q, expanding 1−h₂((1+x)/2)=Σ_{k≥1}x^{2k}/[2k(2k−1)ln2], and bounding each x^{2k} by x². The sum of coefficients is one by continuity at x=1. Balanced two switch directions (weight 1/9 each) and both constants (weight 7/18 each) achieve Q.

Fixed-count auxiliary upper bounds can be assembled by a count-revealing genie, but a two-output specialization alone does not improve the known 0.221765409333… high-deletion slope upper bound. Larger output counts lack the immediate one-variable collapse: conditioning on Hamming weight fixes the count of ones in the received word, but generally does not make the entropy-minimizing alignment simultaneously fit an optimal asymmetric output dual.

## Exact replay

Run `node check.js`. This verifies 325 all-duty comparisons over n=2…26 by integer powers, 4 boundary derivative comparisons, and all 2,044 input words for n=2…10 against the combinatorial row counts. The proof itself supplies the analytic infinite tail. No Lean claim.