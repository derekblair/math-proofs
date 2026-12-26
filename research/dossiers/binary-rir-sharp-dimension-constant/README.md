# Sharp leading dimension constant for exact binary RIR

December 8, 2026. Define u₀(δ) as the least binary address dimension in [Mazor–Pass RIR Definition 7](https://eccc.weizmann.ac.il/report/2026/347/download/) for which a nonempty binary database of length L admits exact recovery with at most δL fixed hint bits. The decoder is not required to be rational-linear. Then

    u₀(δ) = (2 + o(1)) δ⁻² ln(1/δ)    as δ decreases to zero.

The scope is abstract coding. It does not improve the rational-linear GIR used in the counting algorithm or establish any SAT running time. The fitting matrix below is due to [Golovnev and Haviv, Theorem 3.2](https://mirror.theoryofcomputing.org/articles/v018a022/v018a022.pdf); the additional slice rank bound and parameter comparison are stated separately. A targeted search found this close prior art but not the exact RIR leading-constant statement. No priority claim.

## Lower bound

As in companion draft #370, any radius r=ceil((1−δ)u/2)−1 ball in address space has no mutual side information among the bit positions in it. A center contains at least the average L Pr[Bin(u,1/2)≤r]. Holding all other bits fixed shows the hint must distinguish every assignment to those positions; hence the advice fraction is at least the binomial tail.

For any fixed η>0, rule out u≤(2−η)δ⁻² ln(1/δ) for all small δ (η≥2 is trivial). If u remains bounded, the ball has density bounded below, so assume u→∞. In the last floor(√u/8)+1 integers j through r, Stirling's two-sided bounds give atom probability at least c u⁻¹ᐟ² exp[−u D(j/u || 1/2)] for an absolute c>0, since j/u stays in a fixed neighborhood of 1/2. Taylor expansion gives D(1/2−w || 1/2)=2w²+O(w⁴). Here w≤δ/2+O(1/√u), so uniformly in the window,

    uD ≤ δ²u/2 + O(δ√u + 1 + δ⁴u)
       ≤ (1−η/2) ln(1/δ) + o(ln(1/δ)).

Summing the window cancels u⁻¹ᐟ². The resulting lower bound is larger than δ for small δ, a contradiction. This uses arbitrary address maps, including duplicates, and arbitrary exact decoding.

## Upper bound: specialize the integer fitting matrix

Choose u=2k, with addresses all k-subsets S of [2k], and set m=floor(δk)+1 and d=k−m. For small δ and large k, 0≤d<k. The allowed side information is exactly the other k-subsets T with |S∩T|<m, because their Hamming distance is 2(k−|S∩T|).

The Golovnev–Haviv integer fitting matrix has entry M[S,T]=binom(|S∩T|−m,d), using the generalized integer binomial. It has diagonal one, and all off-diagonal entries with intersection at least m vanish. Over the rationals, as a function of T on the Boolean weight-k slice, every row is a multilinear polynomial of degree at most d. On that slice, each monomial x_A of degree |A|≤d is a rational linear combination of only degree-d monomials:

    sum_{B⊇A, |B|=d} x_B = binom(k−|A|,d−|A|) x_A.

The scalar is positive, so the rational rank is at most binom(2k,d). Since the fitting matrix is integral, reduction modulo 2 cannot increase rank (take any minor of larger order). Send one binary inner product per row-basis vector over F₂. Each receiver computes its own fitting-row inner product, then cancels all allowed off-diagonal contributions to recover its bit. This uses at most binom(2k,d) advisory **bits** and is exact.

Let s=k−d=floor(δk)+1. The ratio of this advice bound to L=binom(2k,k) is

    ∏_{i=0}^{s−1} (k−i)/(k+i+1) ≤ exp[−s²/(k+s)].

This follows from ln(1−x)≤−x and Σ(2i+1)=s². For u the least even integer at least (2+η)δ⁻² ln(1/δ), s/k=(1+o(1))δ and s²/(k+s)=(1+η/2+o(1)) ln(1/δ). Thus the ratio is at most δ for sufficiently small δ. Since η>0 is arbitrary, the bounds match. The decoder uses mod-2 linear combinations, which are in general not affine maps on the binary cube over Q.

## Exact author replay

Run `node research/dossiers/binary-rir-sharp-dimension-constant/check.cjs`. Tests cover 21 middle-layer thresholds through u=12; 5,461,052 matrix entries, 2,723,368 forbidden off-diagonal entries, 21,474 exact decoded bits. The replay independently computes the bit ranks for these finite instances. No Lean, independent written review, or GIR execution is claimed.
