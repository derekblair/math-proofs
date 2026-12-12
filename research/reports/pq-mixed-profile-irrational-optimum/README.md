# Rational spectra can force an irrational optimal mixed-profile split

The exact histogram flow gives rational perfect samplers, and the fixed-profile imperfect optimization gives a rational optimal split. Neither statement extends to general imperfect optimization with more than one allowed profile. Here is a two-coordinate, three-symbol counterexample in the ideal pure-phase model. It does not rule out exact algebraic algorithms or imply any limitation on deployed cryptography.

Take independent labeled spectral distributions
`P₁=(9/20,9/20,1/10)` and `P₂=(4/5,1/10,1/10)`,
and let either coordinate be the sole survivor. Split the product matrix into the mass assigned to the row-survivor and column-survivor branches. For an optimum, average over swapping the first two rows, and independently over swapping the last two columns. This does not decrease the value: the per-branch function (Σ√m_i)²/3 is concave in its subnormalized marginals (expand it into linear sums and geometric means). The four blocks H H, H L, L H, L L have product masses .72,.18,.08,.02, where H means the class containing the more probable labels. Let x=(x_HH,x_HL,x_LH,x_LL) be the masses assigned to the row branch, so each entry ranges independently from zero to its block mass. Row totals are r_H=x_HH+x_HL, r_L=x_LH+x_LL. Column totals of remaining mass are c_H=.80−x_HH−x_LH and c_L=.20−x_HL−x_LL. The score is
`[(√(2r_H)+√r_L)² + (√c_H+√(2c_L))²]/3`.

## Exact optimizer and a global certificate

Let a be the unique solution in (.57,.58) of
`2+√(.2/a) = 1+√(.36/(.72−a))`.
The left side decreases and the right side increases strictly. At .57 the left square root exceeds .59 and the right square root is below 1.55. At .58 the left square root is below .59 and the right exceeds 1.6. These bounds follow by squaring the positive rationals and give the opposite endpoint signs.

Set x=(a,0,.08,.02), with row totals (a,.10) and column totals (.72−a,.18). All four totals are positive. The partial slopes of three times the score with respect to positive group totals are:
```text
R_H = 2+sqrt(.2/a)                 R_L = 1+sqrt(20a)
C_H = 1+sqrt(.36/(.72−a))          C_L = 2+sqrt(2(.72−a)/.18).
```
Changing an allocation x_{ij} changes the score by the row slope minus column slope, divided by 3. These numbers give HH slope zero, HL strictly negative, and LH and LL strictly positive: R_H=C_H<2.6, C_L lies between 3.2 and 3.30, and R_L>4.3. The corresponding coordinates are at the correct lower or upper bounds. The tangent is an upper bound for the objective throughout the entire box. This can also be seen without calculus from `2√(xy)≤u x+y/u` for u>0, choosing equality at the reference group totals for each geometric mean. Thus the candidate is globally optimal.

The strict slope signs force every optimizer of the symmetric problem to have x_HL=0 and x_LH=.08, x_LL=.02 (otherwise the tangent inequality is strictly worse). On that line the HH coordinate has the unique stationary maximizer a, by the same strictly monotone slope difference. Therefore the aggregate optimum is unique. A general optimal split also has those same total block masses, since symmetrization keeps aggregate block masses unchanged. Its row labels inside the H class must agree and its column labels inside the L class must agree: averaging two unequal nonnegative entries at fixed positive sum strictly increases their sum of square roots, and thus that branch's squared score, while the other branch is unchanged by that label permutation alone.

## Irrationality

Put u=√(.2/a). The bracket for a gives 5/9<u<3/5. Its defining relation gives
`a=(1/5)/u²,       .72−a=(9/25)/(1+u)²`.
Eliminate a to get
`18u⁴+36u³+4u²−10u−5=0`.
If a were rational, then both u² and (1+u)² would be rational, so their difference would make u rational. The rational-root theorem gives possible positive reduced numerators 1 or 5 and denominators dividing 18. None of their ratios lies in (5/9,3/5), a contradiction. Thus the optimal row-total a is genuinely irrational, and **no rational split attains the optimum**. In particular a conditional sampler whose branch probabilities are all rational on positive input atoms cannot implement an optimal split here, since every input atom has rational mass. This is not an impossibility result for exact random-bit sampling of algebraic irrational probabilities. For this example specifically, the single nontrivial branch probability in HH is a/.72. Exact rational bisection of the defining equation, coupled with a lazy uniform binary draw, decides that Bernoulli comparison almost surely.

## The optimum score itself is irrational

Let G denote the optimal score. At the optimizer, expand the two squares and use the two stationarity square roots u and 1+u to obtain
`3G=131/50−a+(36/25)u=131/50−1/(5u²)+(36/25)u.`
If G were rational, the same u would satisfy the nonzero rational cubic
`72u³+(131−150G)u²−10=0.`

The quartic P above is irreducible over the rationals. It is primitive and its leading coefficient 18 is nonzero modulo 37. In the field with 37 elements its reduction is 18X⁴+36X³+4X²+27X+32. The remainder of X^(37²)−X on division by this quartic is 9X³+24X²+17X+20. The successive nonzero Euclidean remainders are 2X²+22X+34, 23X, and 34, so the gcd is a unit. Any reducible quartic over a field has an irreducible factor of degree at most two. Over the field with 37 elements each such factor divides X^(37²)−X, because its root lies in a field of size 37 or 37². This contradicts the unit gcd. Gauss's lemma then gives rational irreducibility: an integer factorization of the primitive quartic would reduce to a factorization with both degrees unchanged (their leading coefficients multiply to 18). The cubic and quartic cannot share u. Therefore the optimum value G, not only the split, is irrational.

The written proof and algebra were independently audited. The attached checks verify the exact bracket calculations, the polynomial elimination, and the rational-root exclusions and modular irreducibility certificate arithmetic; no claim of a fully formalized optimization, exact bit impossibility, or discovery priority.
