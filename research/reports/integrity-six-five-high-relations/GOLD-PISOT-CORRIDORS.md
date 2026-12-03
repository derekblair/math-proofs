# Exact witness existence for corridors on a common algebraic spectral scale

2026-12-03 extension to [the Fibonacci semilinear reduction](GOLD-MULTI-FIBONACCI-PRESBURGER.md). It replaces single-vertex Fibonacci tails by fixed periodic poset gadgets. Different gadgets can be noncommuting and have arbitrarily large internal degree.

## Template and hypotheses

Fix finite caps and an ordered finite list of repeated sections. Section j is m_j consecutive copies of a fixed finite word of two-port blocks. A port at a cap or block is minimal on entry and maximal on exit. Across successive blocks all comparisons point forward except at most one incomparable pair from exit port to entry port. Fixed end caps and optional absent stubs allowed. Marked query positions may vary with the repetition lengths m_j. Require the matrices below in addition to optional linear constraints on lengths. Integer m_j≥1 suffices; zero sections can also be included by finite cases, with new adjacencies given by the template.

The unmarked transfer M_j for one period is the product of its 2×2 block matrices. Assume these matrices are each diagonalizable over K=Q(θ), where θ>1 is a real algebraic integer with every other conjugate of absolute value at most one. Take θ in a specified embedding. For each j suppose there is a positive λ_j in K such that every nonzero eigenvalue of M_j is λ_j ε θ^(−h), with h a nonnegative integer and ε in {−1,+1}. Zero eigenvalues are allowed with the zero-power case handled separately. All spectral data may be supplied and checked exactly by algebraic arithmetic. The matrices need not have the same eigenbasis and need not commute. The sign argument also applies to any fixed-dimensional transfer representation with the same hypotheses and finite local query filters.

Then the repetition vectors failing 1/3–2/3, or failing Golden Partition, form an effectively semilinear set. This includes length-dependent choice and positions of the successful queries, rather than only uniform correctness of a specified query. It is a decision for each supplied fixed template, not a proof of either conjecture.

## Counting after marking arbitrary query positions

Use the [two-port bridge transfer](INCOMPARABILITY-BRIDGE-TRANSFER.md): M(s,t) counts block orders with incoming swap bit s and outgoing swap bit t. A swap at a stub is possible only if its endpoints are at their adjoining ends. Internal block queries filter entries by their relative order; boundary queries project onto one bridge bit. All other interblock comparisons are deterministic since the only possible inversions are the stubs. If two stubs share a port, the double-swap entry is zero. The (0,0) entry of the product counts literal extensions, with the corresponding filters for each answer cell.

For a fixed number of queries, choose which finite cap, period type, within-period position or stub is marked. Split each repeated section at the finitely many marked period copies or interfaces. For marks in one copy, group them and multiply its fixed filtered matrices in order. A boundary between copies is represented by the corresponding diagonal projection. Ambiguity about positions, order, coincidences and directions is resolved by finitely many templates with linear equality and positivity constraints. The still unmarked chunks have matrix powers M_j^r with nonnegative integer r; the sum of their exponents plus the number of explicit marked copies is m_j. The same unmarked chunks apply to every joint cell, using the exact same cuts. Cross-block deterministic queries may be treated with a constant bit when their order type is fixed.

For each chunk write M_j^r as a finite sum of powers of eigenvalues times fixed projectors. For r=0 use the identity; under positive r suppress the zero modes. Divide out the product of the positive λ_j^r from *every* answer cell. After fixing parities of all r, an integer linear combination of counts has sign given by a finite sum

    S = Σ_i c_i θ^(−e_i),

where the e_i are linear in the unmarked repetition counts and the coefficients c_i belong to K. Their rational denominators can be cleared by a common positive integer to get c_i in the ring of integers of K. This follows by expressing each algebraic number in the power basis of the algebraic integer θ. Noncommuting factors cause no problem: the projectors and marked filters are multiplied in order, while scalar eigenvalue powers factor out.

## Norm separation and elimination

Order the exponents, allowing ties. For the prefix ending at e define A=Σ_prefix c_i θ^(e−e_i). It is an algebraic integer. For each nonidentity embedding σ of K, |σ(A)|≤U_σ:=Σ_i |σ(c_i)|; this is where the conjugate bound is used, and why the coefficients are required in Q(θ), not an uncontrolled extension. Choose rational upper bounds U≥1 for the product of these U_σ, and V for Σ_i|c_i| at the chosen embedding. If A≠0, its nonzero integer norm gives |A|≥1/U. A remaining suffix behind a gap g has normalized magnitude ≤V θ^(−g). Compute a finite cutoff G with UV θ^(−G)<1. For g≥G a nonzero prefix decides the sign, and a zero prefix may be discarded. For 0≤g<G update exactly by A←θ^g A+c_next. True zero is distinguishable. Thus sign is constant on finitely many cells of linear exponent differences (small exact gaps or a gap at least G). In particular all signs in the exact balance and Gold inequalities are Presburger predicates of the unmarked counts.

Quantify positions and take a finite union over templates to obtain the repetition vectors with a successful query or strategy. Take the complement within the nonchain domain, which is also a finite check on the cap/period types and repetition counts. Presburger elimination gives an effective semilinear failure set. Nonemptiness gives literal finite lengths; a satisfying witness query can likewise be extracted if there is one. No polynomial runtime is claimed. For arbitrary variable-order words from a regular language rather than an ordered finite list of periodic sections, complementing a projection to letter counts need not determine absence of a witness in each individual word, so that extension is not asserted.

## Physical noncommuting examples at arbitrary scale

For each integer t≥2 let λ=(t+√(t²+4))/2. It is a quadratic algebraic integer with conjugate −1/λ. Three actual two-port block types have commensurate spectra.

* A contains a chain of length t−1 and an isolated element, which is both ports. Its T=t, and one extension for first or last at the port, but none for both. The matrix A=[[t,1],[1,0]] has eigenvalues λ,−1/λ.
* B consists of three mutually incomparable chains of lengths t,t,(t−1)². Use the beginning of one length-t chain and the end of the other as ports. There are N=t²+1 labels. The first and last events each have probability t/N, and the joint event has probability t²/[N(N−1)]=1/N, by uniform interleaving. Hence B=(e(B)/N) A², where the positive scalar e(B)/N is the joint count.
* C contains a chain of length t² and a singleton, with the singleton as entry and chain maximum as exit. The singleton has one allowable first order; the maximum is last in t² orders, including the first-singleton order. Thus C=[[t²+1,t²],[1,1]]. It has trace t²+2 and determinant one, hence the same eigenvalues λ²,λ^−2 as A², but AC≠CA.

Use θ=λ. Any fixed sequence of repeated sections from these three gadgets meets the hypotheses, with arbitrary fixed caps. Internal queries may be chosen anywhere in long copies. The construction genuinely has two different eigenbases and the maximum degree is unbounded across t. These are examples of the exact decision model, not a claim that their failure set is nonempty or that they exhaust bounded-degree posets.

## Verification and status

Run node check-pisot-corridor.js. It checks 33 exact block count matrices, including the noncommuting spectra for t=2,…,12, 150 literal mixed corridor counts and marked-bridge counts against exact ideal enumeration, and 2,800 norm-gap sign runs against direct quadratic-ring arithmetic. The general elimination proof is written, not end-to-end Lean checked, no priority claim. The gain is movable witness existence over independently long noncommuting periodic sections; the next gap is eliminating the assumption of a fixed number of commensurate sections.
