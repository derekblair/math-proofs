# Quasi-linear prime dependence over finite extension fields

**Written theorem.** Let k=F_(p^e) be presented by a supplied monic
irreducible polynomial of degree e over F_p. The scalar algebraic
coefficient problem with the branch encoding in
[Adamczewski–Bostan–Caruso, §7](https://adamczewski.perso.math.cnrs.fr/Effective_Christol.pdf)
can be solved in

```
   f(d,D) · Õ(p) · poly(e, log p) · (1 + number of base-p index digits)
```

bit operations after digit conversion, plus explicit input processing.
Here d is the number of series variables and D bounds the degree of
its defining equation. The exponents of the polynomial factors in
e and log p are absolute. In particular the p exponent does not
become an exponent of the field cardinality p^e. This extends the
[prime-field one-point algorithm](ONE-POINT-COEFFICIENTS.md);
it does not improve the separate univariate square-root-in-p
method, determine optimal dependence on e, or claim priority.

## Lift the extension, not its coefficients independently

Write g(Z) for the presented irreducible polynomial. Lift it
coefficientwise with nonleading integer representatives in [0,p−1]
and retain leading coefficient one, obtaining G(Z). Gauss's lemma
and reduction modulo p show that G is irreducible over Q: a
nontrivial monic integer factorization would give a factorization
with the same degrees of the monic g. Thus K=Q[Z]/G is a field
with the power order R=Z[Z]/G, free of rank e as a Z-module.
Reduction R/pR gives exactly k. Invert only integers not divisible
by p in R to get the natural coefficientwise reduction map on that
localization. In particular reduction of an exact power-basis
element whose reduced rational coordinates have p-unit
denominators is well-defined.

For a selected coefficient of E^(p−1), lift each coefficient of
E to the appropriate integer power-basis representative in R,
and use the same integer exponent matrix (a,1) as before. Perform
zero-weight saturation and compute the exact factorial-normalized
fibre over K. The positive integral height argument is unchanged:
every occupancy in the requested saturated fibre is below p, so
each factorial denominator is prime to p and **every coefficient**
of the fibre polynomial lies in the localization of R just
described. It follows that integer-p-divisible perturbations in
R preserve the answer in k even when individual pivots over K
are not invertible after reduction. Reduce the completed returned
fibre, then multiply by Wilson's factor −1 in the prime subfield.

## One simultaneous specialization over K

Generic contiguity and row-space forcing for the fixed saturated
configuration extend from Q(x) to K(x) by scalar extension.
Use the same Kronecker exponents (H+1)^j in a symbolic T, with
H the number of moment unknowns. At each shift every nonzero
generic minor becomes a nonzero polynomial in R[T]. Unlike a
real estimate on the absolute values of its algebraic coefficients,
an estimate on its integer coordinate polynomials applies
without choosing any complex embedding or bounding the size of
the algebraic leading coefficient.

Let ||·||_1 sum the absolute values of all integer coefficients
in the power basis, also summed over the powers of T. To multiply
two reduced basis elements, a monomial Z^i with e≤i≤2e−2
is reduced by the relation G(Z)=0. At most e such recursive
levels give a uniform norm bound C_G=(1+ep)^e on the reduced
monomials, hence ||uv||_1≤C_G||u||_1||v||_1. If U bounds the
entry norms of every forcing matrix, the determinant expansion
bounds the norm of every minor by H!(U C_G)^H. Here U is one
plus the largest derivative margin, the target mass, and the
largest row sum of configuration columns multiplied by
1+e(p−1). This is obtained directly from the Euler and
contiguity entries after substitution.

Choose a single t=p(2+H!(U C_G)^H). In every nonzero minor at
least one coordinate polynomial is nonzero. Its integer
coefficient magnitudes are bounded by H!(U C_G)^H, so Cauchy's
root bound ensures that its evaluation at t is nonzero. Thus
all necessary full ranks and forced reads hold simultaneously
at this one characteristic-zero specialization. At a generic
depth the residual target is determined with no interpolation.
The perturbation remains divisible by p coordinatewise in R.

## Bit time and the Frobenius in the section algorithm

Although C_G is numerically exponential in e, its bit length is
O(e log(ep)). All specialized weights and all fixed-size
row-span coefficients therefore have bit length polynomial in
e and log p. For exact inversion of a nonzero K element, form
its multiplication matrix on the e-dimensional Q-basis and
solve it by rational linear algebra (or use polynomial Euclid).
Denominator-cleared coordinates and inverse heights remain
polynomial in e and the input bit lengths, by determinant
bounds. This supplies the step matrices in O_A(poly(e,log p))
operations in bits per step. Clear a common rational denominator
per step; the numerators are matrices over R.

Compose their O_A(p) ordered products by binary splitting.
An intermediate representing a block of L steps has numerator
and denominator coordinate sizes O_A(L poly(e,log p)): each
ring multiplication adds the O(e log(ep)) reduction bound,
and each fixed-size matrix summation adds a parameter-only
factor on norms. Fast integer arithmetic, even with elementary
polynomial convolution and reduction in degree e, makes the
whole balanced product Õ_A(p) poly(e,log p) in bit time.
Reducing the completed result costs at most this time.

For general algebraic sections use exactly the numerator updates
and derivative-jet ratio of the reference Algorithm 1. When
applying a section, take the inverse Frobenius on its selected
coefficients in k, by raising to p^(e−1); in the final ratio
apply the forward Frobenius as many times as there were digits
(read the count modulo e). Modular exponentiation costs only
polynomially many operations in e and log p. No factor p^e
is needed for that arithmetic. The candidate numerator supports
and the number of required selected power coefficients remain
bounded solely by d,D. All selected lifts therefore fit the
stated total bit bound. For a rational P/Q over k, the semilinear section formula
still reads S_r(P/Q)=S_r(PQ^(p−1))/Q: use
Q(x)^p=Q^(F)(x^p), with the coefficient Frobenius twist F,
and S_r(U(x)V(x^p))=S_r(U)(x) V^(F^(-1))(x).
Thus the denominator stays Q and only the selected numerator
coefficients use inverse Frobenius.

## Reproduction and limits

[The reference implementation](extension-field-fibre.py) uses
an exact lifted number field and ordered rational moment maps.
It forces the p-divisible specialization on nonprime weights
in F4, F9 and F25 and checks against closed factorial formulas.
It independently checks the full section algorithm against
Catalan coefficient formulas and a singular bivariate branch
with nonprime coefficients, and makes six actual selected-power
section computations. Its dense oracle is deliberately limited
to small fixtures and not part of the claimed algorithm.
[Lean](ExtensionFibre.lean) verifies the factorial unit in an
arbitrary characteristic-p field, the divisible perturbation
congruence, and the coordinate nonvanishing implication. It
does not formalize the complete number field transport or the
bit bound. Run `bash verify-extension-field.sh` with the pinned
toolchain. No cryptographic application, deployment or
performance benchmark is claimed.
