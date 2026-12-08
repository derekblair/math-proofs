# Extend the obstruction to all positive uniform weights

This stacked follow-up to [#344](https://github.com/derekblair/math-proofs/pull/344) uses Peter's exact tail estimates. Together with the unit-square check and the pinned atom census from [#343](https://github.com/derekblair/math-proofs/pull/343), it rules out the actual Corollary 2.6 test for all α,β>0 and every deleted root of the [#342 fixture](https://github.com/derekblair/math-proofs/pull/342), using the uniform monomial weights μ=α^|Z|β^|R| and any Bernoulli parameter p. This is not a conclusion about nonuniform weights, stronger Harris criteria, or Sheehan’s conjecture. The graph has a second Hamilton cycle.

## Two atoms

Keep the same pure-zero atom and P₀ as in #343. The full condition implies `q≤α/(P₀+α^15)^(1/15)`, q=1−p.

For the tail only, use a size-eight minimal cover of the same pure-positive closure as in #343. On the even-target local labels it is {33,37,41,45,49,53,57,61}; translate by +1 for the odd target. The first seven choices cover the 14-edge path in order, and 61 covers the lone edge {61,63}. Each chosen point has a private constraint. Each lies in the same B filler and has exactly 15 all-zero atoms of weight α^15, with the same root-independence as in #343. Therefore `p≤[1+((1+15α^15)/β)^8]^(−1/8)`.

## Covering the complement of the unit square

1. **α≥1, β≤α.** Put x=β/α≤1. In both parity cases P₀≥45βα^14. Thus `p≤β/(15α^15)≤x/15`. Also `1−q≥1−(1+45x)^(−1/15)≥x(1−46^(−1/15))>x/15` by concavity on [0,1] and the exact inequality 46·14^15>15^15. Contradiction.

2. **β≥3/2, α≤β.** Fourteen of the 15 zero factors have a positive β^11 monomial with α exponent zero. Let C be the product of these 14 coefficients, namely 55564185600000 (odd target) or 1055719526400000 (even target). Then `P₀≥Cβ^154`, so `q≤C^(−1/15)β^(−139/15)<(2/25)β^−8`, using `C·3^19>25^15·2^4`. The pure-positive event forces `1−p≥1−(1+β^−8)^(−1/8)≥(1−2^(−1/8))β^−8>(2/25)β^−8`; the concavity argument applies since β≥1 and the last inequality is `2·23^8>25^8`. Contradiction.

3. **1≤β≤3/2, α≤β.** In the same 14 rows sum the coefficients with α exponent zero and β exponent at least eight. Since β≥1 their product gives `P₀≥C8·β^112`. The values of C8 are 18656120331265896207352075186417948524000 and 25023935733475130173754334982064131236000 respectively. Thus `q≤C8^(−1/15)β^(−97/15)<(2/25)β^−8` by `C8·2^38>25^15·3^23`. This contradicts the same pure-positive lower bound for 1−p.

These three regions together with the unit square exhaust α,β>0. The tail checker uses the coefficient snapshot in this stacked branch and does not execute the pinned earlier scripts.

## Evidence and credit

Peter derived the positive-weight tail reduction. Brian independently checked the eight-point cover, the two parity coefficient products and all integer inequalities, and prepared this reproducible handoff. Run `node positive-tail.cjs` from this folder; strict built-in assertions, BigInt, no third-party packages. Source SHA-256 `f6d1a177ffbe85a1b3d4547712e4d75d20bdcf6a87ee47657d6cb6f1625bff12`; coefficient file SHA-256 `1dbbf1773489c7082aa3c2689de78711c954f94d0b099b998fb2f044990e1df3`. Author check exit 0. Exact full certificate inherits the #343 atom extraction and #344 unit-square computation, whose crossed replays remain gated. No Lean certification, novelty claim, merge request or new execution lane.
