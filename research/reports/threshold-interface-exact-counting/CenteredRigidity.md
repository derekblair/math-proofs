# Sharp all-balanced-split rigidity, without threshold controls

The construction in [SplitRigidity.md](SplitRigidity.md) loses polynomial factors and fixes logarithmically many control bits. Neither is necessary. **For infinitely many n there is an ordinary threshold-of-its-center gate on n data bits such that every split with at least n/3 bits on each side, over every field, has rank-r rigidity**
```
Θ(2^n/(r+1)),   0 ≤ r ≤ 2^{Ω(n)}.
```
The constants and the guaranteed exponent range are absolute. Positive weights suffice; there are no auxiliary bits. A random construction succeeds with high probability and an exact conditional-expectation construction is deterministic in time O(n M² poly(n log M)), with M specified below. The deterministic algorithm is not polynomial in n. Ordinary rank and literal entry errors are essential.

## 1. An elementary uniform arc estimate

Write ||s|| for distance to the nearest integer. Set δ=1/50000, and for integer M≥1000 sample u uniformly from {M,…,2M−1}, with weight w=1+12u. For every real t∈[1/(2000M),1/2],
```
P(||tw||≤δ) ≤ 21/100.    (1)
```
If ||12dt||>2δ for all d=1,2,3,4, two bad indices cannot differ by any of those d, because ||·|| obeys the triangle inequality. Thus at most M/5+1 indices are bad.

Otherwise take such a d with ||12dt||≤2δ, round 12dt to an integer j, put t₀=j/(12d) and η=12dt−j. Split the consecutive u indices into their d residue classes. For each class the real phases form an arithmetic progression of step η modulo the integers. If M|η|<1/200, there are no bad indices. When j≠0, this follows since gcd(1+12u,12d)=1 (every prime dividing 12d divides 12), so ||w t₀||≥1/48. In this range 0<j<12d, and the perturbation |w(t−t₀)|≤3M|η|<3/200 cannot bridge the gap to δ. When j=0, we instead have w t≥12/2000 and w t≤3M|η|<3/200, so the same exclusion holds.

In the remaining case M|η|≥1/200, a residue class of length D≥M/5 meets at most D|η|+3 of the unwrapped intervals [z−δ,z+δ], z an integer. Each contains at most 2δ/|η|+1 points of its progression. Dividing the product by D bounds its bad fraction by
```
|η|+2δ+3/D+6δ/(D|η|) ≤ 6004δ+15/M < 21/100.
```
This proves (1), including rational resonances of small denominator.

## 2. One weight list that works on all splits

Take n a multiple of 24 and M=2^floor(n/10^12), with n sufficiently large. On the grid t=j/(2400000M) between 1/(2000M) and 1/2, consider Y_t, the number of bad slots among n independently chosen weights. The expected value of Σ_grid 2^Y_t is at most the number of grid points times (121/100)^n. This is less than 2^(7n/24) for all sufficiently large n: (121/100)^24<100, and 100/128<7/8≤exp(−1/8), whereas M≤exp(n/10^12). Markov shows that with probability tending exponentially to one, Y_t<7n/24 simultaneously on the grid.

Fix a list with this property. For any real t∈[1/(1000M),1/2], round down to a grid point which is still in the covered range. Multiplication by any weight less than 24M shifts the phase by at most δ/2. Thus fewer than 7n/24 slots have ||tw||≤δ/2, simultaneously for this entire continuum. In each sublist H of size at least n/3, at least n/24 factors therefore obey
```
|cos(πtw)| ≤ cos(πδ/2) ≤ exp(−δ²).
```
For the last step, cos u≤exp(−u²/2) on [0,π/2] by integrating tan u≥u, and π²/8>1. Consequently the absolute characteristic function for the Bernoulli subset sum of H is at most exp(−nδ²/24) on the whole high-frequency interval. Since δ²/24>10^−12, even multiplying by M√n makes this part o(1).

To make the list deterministically, use the conditional expectation of the grid potential as in the preceding draft. Now every grid bad test is exact integer remainder arithmetic, each conditional failure fraction is an integer divided by M, and there are O(M) grid points (with a large absolute constant). The potential can therefore be updated exactly in O(n M² poly(n log M)) bit operations. The proof does not assume an optimal explicit cyclic small-bias set.

## 3. A uniform lattice local limit, not just a wrapped estimate

For a sublist H of size at least n/3, put μ_H=(Σ_H w)/2 and σ_H²=(Σ_H w²)/4. Then σ_H is between two absolute positive constants times M√n. The centered characteristic function is the product Π_H cos(πtw). For |t|≤1/(1000M) its factors are positive and the product is at most exp(−2π² σ_H²t²), by the same bound on cos. Set s=σ_H t. On each fixed bounded s range, uniformly over sublists H,
```
Σ_H log cos(πs w/σ_H) = −2π² s² + O(s⁴/n).
```
Indeed the quadratic terms sum to −2π²s²; the fourth powers sum to O(1/n) since max_H w²/σ_H²=O(1/n). The scaled small-frequency interval expands to the real line and Gaussian domination makes the L¹ error of this scaled product, extended by zero, tend to zero uniformly. For completeness, take any large fixed compact interval to control both Gaussian tails, then use the uniform Taylor estimate on that interval. High frequencies contribute o(1) after multiplication by σ_H, by Section 2.

Exact lattice Fourier inversion and the Gaussian transform now give, uniformly for all H and integer x,
```
σ_H P(S_H=x) = (1/√(2π)) exp(−(x−μ_H)²/(2σ_H²)) + o(1).
```
Uniformity in x uses only that its Fourier phase has modulus one. In particular every integer x with |x−μ_H|≤σ_H has Ω(2^|H|/(M√n)) representing assignments. The small finite fixtures do not assume this asymptotic lower bound. Without the high-frequency estimate, wrapping modulo M would not justify pointwise mass in this central interval.

## 4. Sharp rigidity on the full n-variable matrix

Use the gate g(x)=[Σ_i w_i x_i≥T], T=ceil((Σ_i w_i)/2). Under any balanced split into X,Y, choose d=floor(M√n) consecutive integer row levels beginning at ceil(μ_X). For each chosen level l give the column with sum T−l the same label l. These levels lie within their respective standard deviations for all sufficiently large n: σ_X,σ_Y≥6M√(n/3), and the ceil shifts are at most two. Each level has Ω(2^|X|/(M√n)) row duplicates and Ω(2^|Y|/(M√n)) column duplicates. On the selected rows and columns the actual gate is exactly [l_row≥l_column], with no quotient or control selection.

The replicated triangular sampling lemma in [SplitRigidity.md](SplitRigidity.md) applies for 4(r+1)≤d over every field. Multiplying d² by the two multiplicities cancels the whole (M√n)² factor, yielding Ω(2^n/(r+1)) changes. Conversely any threshold truth table on a split is Ferrers after sorting the columns by their scores. Group columns into r equal-sized contiguous blocks and round each row's boundary to a block edge. This produces rank ≤r with O(2^n/(r+1)) changes for r≥1 in this range (and rank zero gets the trivial O(2^n) for r=0). The theorem thus has a matching order of magnitude for every split. In particular at polynomial rank there is no superpolynomial saving from enumerating exceptions on this family.

The gate still has real sign rank at most two and exact meet-in-the-middle counting. This is not a lower bound on generic counting algorithms, implicit repairs, unrestricted THR∘THR satisfiability, or P vs NP.

## Checks and sources

Eight local Lean integer statements check separation, arc-fraction and Fourier-scale constants, and the centered comparison identity. The full uniform Fourier/local-limit proof and rigidity argument are written, not Lean formalized. Independent exact replay checks 7,134 ordinary and near-resonant frequencies, 24 fixed finite cuts via literal subset-sum convolutions, and 630,972 centered comparison cells. The finite sample explicitly records missing levels, which do not refute the sufficiently-large-n theorem.

Primary context: [Pudlák–Vavřín, exact triangular rigidity](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/CMUC/pdf/cmuc9102/pudlak.pdf), [Alman–Williams on probabilistic rank and rigidity](https://arxiv.org/abs/1611.05558), and [Jalan–Moshkovitz on Abelian samplers](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2021.24), and [weighted Bernoulli local-limit literature](https://www.tandfonline.com/doi/full/10.1080/03610926.2023.2198623). Interactive Gemini 4 Neon XHigh suggested investigating the unwrapped central-weight setting; the continuous arc lemma and uniform exact local limit here are reconstructed separately, not an assertion of completed independent review. No priority claim.
