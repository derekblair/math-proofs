# A sub-enumeration algorithm for every fixed quadratic squarefull kernel

**Theorem.** Fix a positive integer A and k≥3. Given a binary cutoff X, the least positive t such that A t²+1 is k-full and at most X, or a certificate of absence, can be computed in deterministic soft-O(X^ρ_k) bit time and polylogarithmic working bits, where

```
ρ_k = max over 2≤m≤k of (m−1)/(mk+m(m−1)/2).
```

In particular, for each fixed A the cubefull case takes soft-O(X^(1/6)). When A=a³ for a fixed squarefree a, this is the entire forward branch of Erdős #366 for that squarefull kernel. The constants depend on A and k; this theorem does not by itself allow summing over all growing kernels in competing asymptotic time. It extends [the Gaussian branch](GAUSSIAN-SQUARE-FIRST.md) even to nonprincipal ideal classes.

## 1. Peel the exceptional primes and principalize the k factors separately

Write A=D b² with D positive and squarefree, let ω=√−D, and let α=1+b t ω in the ring of integers O of Q(ω). Its norm is A t²+1. Any common prime ideal of (α) and its conjugate divides (2), as their generators sum to 2. Outside primes over 2, an inert prime cannot divide α because it would also divide its conjugate; similarly for a ramified prime, which is its own conjugate. For a split prime p only one prime above it can occur, and the valuation of p in the norm is then exactly that ideal valuation. Standard facts about quadratic ideal factorization and class numbers can be found in [Conrad's factorization notes](https://old.mccme.ru/dubna/2017/notes/kconrad-quadraticideals.pdf) and [the class-group notes](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgpex.pdf).

Thus every actual solution has an ideal factorization

```
(α) = J ∏_{e=k}^{2k−1} I_e^e,
```

where J comes from finitely many offsets: for each prime ideal over 2, keep its valuation in J if it is less than k, otherwise keep none. For every remaining valuation ≥k, put its least nonzero residue mod k into the corresponding exponent k+r, and put the rest into the kth power. This uses only existence of ideals; the algorithm does not factor α for an unknown t.

Choose one fixed integral ideal from each ideal class of O. For each e take C_e to be the representative of the inverse class of I_e, so C_e I_e=(z_e) for some nonzero z_e in O. Then

```
(α) = (J ∏ C_e^(−e)) (∏ z_e^e).
```

For each finite choice of J and C_e keep it only when the fractional ideal in the first parentheses is principal. Choose a generator κ of that ideal once and for all. There is a unit ε with α=ε κ∏z_e^e. These finite choices really can be precomputed: the Minkowski norm bound supplies a finite enumeration of integral ideals containing representatives of every class, and to check if a given fractional ideal is principal, clear denominators and check whether the resulting integral ideal contains an element whose norm equals its ideal norm. This checks a finite, effectively enumerable norm shell. The unit group is finite in every imaginary quadratic field.

It suffices to enumerate over *all* integral z_e with the norm bounds, not only those for which C_e divides (z_e). For soundness directly require the product to equal 1+b t ω for t a positive integer, and test the rational valuations at 2 and every rational prime in the support of the fixed ideals C_e and J. There are only constantly many such primes. Outside this support the norm is a product of integer prime powers of exponents either zero or ≥k, because κ has zero valuation there and each e≥k. Thus the relaxed search introduces no false solution.

## 2. Enumerate everything except the largest norm

In a finite outer choice, put X'=X/N(κ). Since N(ε)=1, the norm constraint is ∏N(z_e)^e≤X'. Call the factor of largest norm the free one. A norm disc of radius squared R in O contains O_D(R) integral elements, enumerated by exact integer-coordinate loops in an ellipse. For the remaining k−1 factors, the [same sorted-log argument as for the Gaussian branch](GAUSSIAN-SQUARE-FIRST.md#3-general-fixed-fullness) bounds their product of norms by (X')^ρ_k. The count in each dyadic box is at most a constant times that product, and there are only polylogarithmically many boxes. As before, the recursive loops bound the next norm by substituting 1 for all unchosen fixed norms and the current largest norm for the free norm. Every visited prefix is extendible in this norm relaxation, so enumeration adds no larger exponent and uses only O_k(1) live coordinates. Units and ties may produce duplicates, which do not matter for the least answer.

## 3. Recover the remaining integral factor in two slope charts

The free-factor row is Re(K z^e)=1 with K=ε κ times the fixed powers, and N(z)≤M with M predetermined by the row. Write z=(u+vω)/2 with integer u,v and check membership in O at the end. No quarter rotation is assumed available. Set g=gcd(u,v)>0, and let (u',v')=(u/g,v/g). There is a fixed positive integer H such that H Re(K(u+vω)^e/2^e) is integral for all u,v and every fixed-factor row and outer choice: each input integer z_e has coordinates in (1/2)Z, and only the fixed denominators of κ are additional. Thus any wanted g has g^e|H. Enumerate those constantly many g, use the reduced coordinates, and move the factor (g/2)^e into K. This replaces the absolute lower bound for |K| by another positive constant but leaves the angular and complexity arguments unchanged, since all fixed factors have norm at least one.

Use either real denominator q=|u'| with signed ratio r=v'/u' or imaginary denominator q=|v'| with signed ratio r=u'/v', taking the larger absolute coordinate. Keep both signs of the denominator when lifting a convergent back to z. Then |r|≤1, q≥1, and the corresponding directions, modulo π, are given by
```
f₀(r)=arg(1+rω),    f₁(r)=arg(r+ω).
```
They are smooth and strictly monotone on [−2,2], with derivatives bounded in absolute value above and away from zero by fixed constants. The target implies |cos(arg K+e arg z')|=1/(|K||z'|^e), where z' uses the coprime coordinates. Because |z'|≥q, there is a zero angle at distance O_{D,k,κ}(q^(−e)). For sufficiently large q this zero lies in the chosen chart on [−2,2] (the slopes in [−1,1] have a fixed positive angular margin), so its root slope differs from the wanted rational by at most 1/(4q²). Check the constantly many smaller q literally. The roots are those of one of the nonzero real polynomials Re(K(1+rω)^e) and Re(K(r+ω)^e), with rational coefficients after clearing denominators. All finite roots in this range are simple: `cos` has nonzero derivative at its zeros, the phase map has nonzero derivative, and the magnitude never vanishes. Distinct roots are separated by a positive fixed distance, because zero directions are spaced π/e and the derivatives of f₀,f₁ are bounded above.

Take a sufficiently fine constant rational grid, isolate by exact signs including endpoint zeros, and bisect to error at most 1/(32Q²), where Q=O(√M+1) is an integer upper bound on denominators. Each original rational is a convergent by Legendre's criterion. Reconstruct with the two allowed denominator signs, check the cutoff, membership in O, and the exact original equality. Per row this costs only polylogarithmic bit time and working space, and recovers all candidates. The finite outer loops and the dyadic count prove the theorem.

## 4. Runnable specialization: the first nonsquare squarefull kernel

For A=8, take α=1+2t√−2. Its norm is odd and the ring is norm-Euclidean, so J and the negative ideal-class corrections are unnecessary. Its only units are ±1. The reference `quadratic_norm_replay.js` uses the two charts in Z[√−2] with target real part ±1 and normalizes the sign of the final coefficient. For normalized q≥16 the inverse phase derivative is at most 7 while the slope stays in [−2,2], and the zero direction is within π/(2e q^e). This gives slope error less than 4/q^e≤1/(4q²) and the grid step 1/8 is smaller than root separation π/(e√2). It checks five small full cutoffs by literal factorization and checks both charts with planted fixed rows.

The nonprincipal ideal-class extension is a proof, not an implemented enumeration of class representatives; no result here is Lean-verified or covers all squarefull kernels at once.

The exact replay passes 81 planted fixed rows and 187,110 literal comparisons, plus all five small complete checks. For A=8 it finds no t through cutoff 10^30: 179,947 fixed rows solved and 1,011,168 discarded by a common divisor of the fixed coefficients. Replay: `node quadratic_norm_replay.js 1000000000000000000000000000000`.
