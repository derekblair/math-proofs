# A finite separator bound for three-chain interior runs

This is a structural restriction on the width-three route to 1/3–2/3, not a proof of width three. It replaces a continuum or large-block approximation by an exact extension-count factorization whenever the endpoint of the run is comparable with every element except the pivot.

## Separator assumptions

Take the three-chain setting and four sentinels in [TwoSidedFrontier.md](TwoSidedFrontier.md) and write the run as a₁,…,aₜ followed by b, with all aᵢ incomparable to b. In addition assume that every element other than aₜ and b is either below or above aₜ in the poset itself. Each of the four good sentinel directions has probability above 2/3 in a hypothetical application (absent heads are vacuous). Suppose the pivot probability p = Pr(aₜ < b) is also above 2/3.

Let D be the induced lower poset including aₜ, so aₜ is its greatest element. Let T be the upper poset on b and all elements above aₜ. Set R=e(T)/e(T−b). For a uniform extension w of D let k(w) be the number of ways to insert b before aₜ, and ρ=E_D k. Since all predecessors of b are in D−aₜ, k≥1. When both lower sentinel comparisons hold in w, every pivot predecessor is before a₁ and hence k≥t. Edges b<z constrain only the upper part. All extensions of the original poset with aₜ<b are exactly a lower word followed by an extension of T, with no bias on either factor. All extensions with b<aₜ are a lower word with one of its k legal slots selected, followed by an extension of T−b. In particular

    p = R/(R+ρ),        so ρ < R/2.

### Upper bound

Within T, b is minimal, and b before both upper heads is precisely b first. Each upper failure conditionally on aₜ<b has probability <1/(3p)<1/2. The common-pivot Shepp inequality applied in T therefore gives 1/R>1/4, equivalently R<4. If either upper comparison is forced, it instead gives R<2, contrary to ρ≥1 and ρ<R/2.

### Lower bound

The full distribution of lower words is not uniform: its probability relative to the uniform lower-word law is (R+k(w))/(R+ρ). Let f(w) be the failure indicator of either lower comparison. Its full probability is E_D[(R+k)f]/(R+ρ). Since k≥1 and this probability is below 1/3,

    E_D f < (R+ρ)/(3(R+1)) < R/(2(R+1)).

Apply Shepp in D with common pivot a₁. The probability q that both lower comparisons hold is strictly greater than [(R+2)/(2(R+1))]², and that square is above 9/25 when R<4. For t≥2, from k≥1 and k≥t on the joint lower-good event we get

    1 + (t−1) [(R+2)/(2(R+1))]² < ρ < R/2.

It follows that **t≤3** regardless of the internal structure above or below the separator. For t=3 the rational estimate requires R>86/25; the full displayed inequality requires R³−R²−7R−6>0, or R>3.4944928…, so in T the pivot would have to win both head-to-head comparisons yet have first-place probability below 0.2861646…. If T is a disjoint union of its three chains, with b on a chain of length d and rivals on lengths r,s, the conditional upper margins imply d>max(r,s): the first-head precedence probability between B and A is d/(d+r). Here R=(d+r+s)/d<3, so **t≥3 is impossible for arbitrary lower poset** in this case. Neither conclusion assumes uniformity after arbitrary ideal conditioning.

## Two exact checks of the remaining obstacles

1. The suggested universal conditional cap Pr(aₜ<b | both lower good)≤1/4, based only on the four strict sentinel margins, is false. In the 11-vertex fixture all four margins are ≥48/66>2/3 and t=3. The conditional probability is 24/48=1/2. The pivot margin itself is only 36/66; this is not a counterexample to the five-margin t=3 assertion.
2. The stronger tail conjecture that a pairwise winner among three minimal heads must have first-place probability at least 1/3 is false. The 12-vertex three-chain fixture gives wins 2726/5412 and 2709/5412 but first-place 1708/5412≈0.315595. This does not cross the relevant 0.286165 threshold. A bounded randomized scan also found a 26-vertex tail with first-place about 0.31288; neither a census nor a bound.

Lean computes the two fixture counts and checks the integer contradiction at t≥4 and the coarse 86/25 cutoff. The relationship between the Lean recurrence and linear extensions, the separator factorization, Shepp's theorem, and the sharpened cubic cutoff are written arguments, not end-to-end Lean. The independent Node replay checks 235,762 literal separator extensions and the 5,412 tail extensions. Source: [Shepp's XYZ theorem](https://doi.org/10.1214/aop/1176993791); [Chan–Pak survey, §§7–8](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf) gives related deletion and rank correlations. A supported public index was checked; no full conjecture or priority claim.
