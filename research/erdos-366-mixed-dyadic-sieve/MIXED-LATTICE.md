# A sub-cube-root exact algorithm for the unrestricted finite mixed search

**Theorem.** Given X in binary and a choice of orientation, an exact deterministic algorithm finds the least positive consecutive pair, both at most X, with those fullness thresholds in the chosen order, or reports none, in soft-O(X^(159/482)) bit operations and soft-O(X^(1/5)) working bits. The algorithm applies separately to either orientation. The open orientation of Erdős #366 is squarefull first and cubefull second. If one asks for any pair with the orientation unspecified, the previously known (8,9) already settles that version for X≥9, with no smaller pair; this is not a speed claim for that trivial choice. The exponent 159/482 ≈ 0.329876 is strictly below 1/3. This improves the cube-root endpoint search in [BATCH.md](BATCH.md) adapted to retain a running minimum for the same chosen orientation, not just an equal-threshold or perfect-power slice. It does not answer [Erdős #366](https://www.erdosproblems.com/366) at unlimited size.

Write a squarefull endpoint as A x², A=a³, and a cubefull endpoint as B y³, B=c⁴d⁵, in canonical form with a,c,d squarefree and c,d coprime. There are O(V^(1/3)) squarefull kernels A≤V and O(V^(1/4)) cubefull kernels B≤V. The latter follows by summing c≤(V/d⁵)^(1/4) over d. These counting bounds hold even when squarefreeness is ignored. The small-kernel stages can stream these superset generators without factoring: any reported A x² or B y³ is still squarefull or cubefull respectively. Canonical representations ensure coverage. Keep one hit or the least one; this decision/least-witness result needs no output deduplication.

## 1. A weighted fixed-kernel search by higher-order lattice lifting

Fix A,B≤X and δ∈{−1,1}. We want positive y,x such that A x²=B y³+δ, with both endpoints at most X. Check y=1 directly. In a dyadic range Q≤y<2Q, Q≥2, put P=√(BQ³/A), and f(y)=√((B y³+δ)/A). If P<1/4 then f(y)<1 on the whole range; skip it. Otherwise P₀=1+floor(P)=O(P). Fix integers d≥1 and 1≤s≤d+1. The choices below will be d=20,s=12.

Take a block starting at integer y₀ in the range, with 0≤h=y−y₀<H≤Q/8. Consider the integer vector
```
(h, h², ..., h^d, x, hx, ..., h^(s−1)x)
```
of dimension D=d+s. Put E_j=C_d P₀ H^(d+1)/Q^(d−j+1), for 0≤j<s and a sufficiently large constant C_d. The last s coordinates lie within E_j of the polynomial obtained by multiplying h^j by the degree-(d−j) Taylor polynomial for f at y₀, with rational approximations to its coefficients. That polynomial in h has degree at most d, and thus is an affine function of the first d coordinates.

Here is one uniform control on these strips. On the complex disk |z−y₀|≤Q/4, choose the analytic branch via z^(3/2)(1+δ/(Bz³))^(1/2). The disk is in the right half-plane and |δ/(Bz³)|<1, so the branch exists; |f(z)|≤5P follows from |z|≤(9/4)Q. Cauchy's coefficient estimate bounds the kth Taylor coefficient by 5P(4/Q)^k. At |h|≤Q/8 the tail after degree d−j, multiplied by h^j, is at most 10P · 4^(d−j+1) H^(d+1)/Q^(d−j+1). Taking C_d=32·4^(d+1) also leaves room for absolute coefficient errors ≤(2X)^(−2d−10). Compute the coefficients by expanding the square root of the cubic normalized by its positive value at y₀: the Taylor coefficients divided by f(y₀) are rational by formal squaring, and f(y₀) has arbitrarily precise rational bounds from integer square roots. For fixed d this uses polynomially many bit operations in log X.

The strips and coordinate intervals [0,H^i] for the first d coordinates define a rational affine box. Subtracting the affine predictions from the last s coordinates has determinant one. Put
```
L = d(d+1)/2 + s(d+1)
C = s(d+1) − s(s−1)/2.
```
Its volume is at most (2 C_d P₀)^s H^L / Q^C. Choose the largest integer H≤Q/8 such that 2 D! (2 C_d P₀)^s H^L≤Q^C. If none exists, inspect one y at a time in that dyadic range. The volume of a full-dimensional simplex with integer vertices is at least 1/D!, so all the integer points of a box with the indicated bound lie in a proper affine subspace. This conclusion is about all lattice points of the box, even those that do not satisfy h^i or the other monomial identities.

Find a hyperplane containing that affine span using fixed-dimensional exact integer linear programming. Find any integer point; to enlarge a current span, express its defining rational equalities and ask whether an integer point violates one, splitting a violation into two strict signs and clearing denominators to use non-strict integer inequalities. There are only constantly many such feasibility/witness calls for fixed D. The standard [fixed-dimensional integer programming theorem](https://doi.org/10.1287/moor.8.4.538) gives polynomial time in the input length with D fixed. This thin-body construction is related to [Elkies's near-curve methods](https://arxiv.org/abs/math/0005139), but the following search and exponent use the displayed higher-order monomial lift and all three kernel regimes.

On the lifted curve, the hyperplane becomes U(h)+V(h)x=0 with not both polynomials zero, deg U≤d and deg V≤s−1. Substitute A x²=B(y₀+h)³+δ to obtain
```
A U(h)^2 − (B(y₀+h)^3+δ)V(h)^2 = 0.
```
This polynomial is nonzero: if both terms are present their degrees have opposite parity. If V=0 the first square is nonzero. Exact fixed-degree root isolation and rounding/testing supply all integer h in the half-open block, and then the original square equation supplies x; in particular there is no division by V(h) at its zeros. This step costs polynomially many bit operations in log X.

The number of blocks in the dyadic range is O(1+(P^s Q^(L−C))^(1/L)), absorbing constants depending on d,s. The cap at Q/8 contributes a constant; rounding a positive block length to an integer changes the bound by a constant, and when no block exists the displayed bound also covers a scan of Q positions. Since Q≤(X/B)^(1/3), substitution gives soft-O(X^α A^(−β) B^(−α+β)) per fixed pair, where
```
α = (1 − s(d−s/2)/L)/3,    β = s/(2L).
```
For d=20,s=12 this gives D=32, L=462, C=186, α=7/33, and β=1/77. The displayed per-pair bound is at least one for A,B≤X, so it absorbs the constant block term.

## 2. Three complementary searches cover every canonical representation

Use the thresholds U=X^u and T=X^θ, more precisely their integer floors. Use fast bit arithmetic in the batching phase.

1. **B≤T and A≤U.** Stream both kernels and apply the higher-order search. Summing A^(−β) and B^(−α+β) dyadically over the canonical generators (or their counting supersets) costs soft-O(X^[α+u(1/3−β)+θ(1/4−α+β)]). The sums are dominated by their upper ends because both powers are positive for the chosen α,β.
2. **B≤T and A>U.** Now x≤X^((1−u)/2). Instead of fixing A, stream x and B, and solve the same relation as a signed binomial cubic: x² a³−B y³=δ. Put α₀=(B/x²)^(1/3). Exact factorization of the cubic difference gives |a/y−α₀|≤1/y³, and gcd(a,y)=1. For y≥3 this is at most 1/(3y²). Approximate α₀ by floor(Sα₀)/S with S=16 floor((X/B)^(1/3))² using one integer cube root. Every such solution remains within 1/(2y²) of this rational and hence is a convergent by Legendre's criterion, as in [SYMMETRIC-CF.md](SYMMETRIC-CF.md). Check y=1,2 directly and validate the integer equation, positivity and cutoff for every convergent. It is harmless to accept a noncanonical representation of a genuine solution. This costs soft-O(X^[(1−u)/2+θ/4]).
3. **B>T.** Stream cubefull endpoints by B and y, and test both neighbors for squarefullness using [BATCH.md](BATCH.md). For this unrestricted phase there is no need to recover the squarefull kernel. With O(V^(1/4)) cubefull kernels through V, the number of generated endpoints is O(X^(1/3)T^(−1/12)) by dyadic summation. The kernel generator itself costs soft-O(X^(1/4)), and the product/remainder sieve costs soft-O(X^(1/5)) workspace and this much setup and partial-batch overhead. Both overheads are below the exponent below. The other phases stream kernels or x and use only polylogarithmic space for the fixed-dimensional arithmetic.

Take θ=10/241 and u=87/241. The three time exponents are exactly equal:
```
α+u(1/3−β)+θ(1/4−α+β) = (1−u)/2+θ/4 = 1/3−θ/12 = 159/482.
```
Every pair has a canonical form in one of the three searches. All reported witnesses satisfy the actual neighbor equation and bound, so neither kernel filtering nor lattice lifting introduces false positives.

The theoretical family can lower the exponent slightly. The equality equations for arbitrary admissible α,β give θ=(2/9−α+β/3)/(5/9−α+β/3), u=(1+2θ)/3. Choose s/d approaching τ=(√5−1)/2 as d grows through fixed choices. Then α tends to τ/3 and β tends to zero. For every fixed ε>0, a sufficiently large *fixed* dimension gives exponent at most 1/3−(2−3τ)/(12(5−3τ))+ε, about 0.32947+ε. The concrete reference below uses d=20,s=12; this limiting calculation is not a new implementation or measured result.

## Verification scope

`python mixed_lattice_exponents.py` checks the exact parameter balances, rational Taylor coefficient recurrence, strip containment and volume at four dimension choices including D=32, and signed cubic continued-fraction cases against literal scans. The affine-span version above can use a standard exact integer programming subroutine; [the companion](MIXED-LLL-REPLAY.md) gives a whole three-phase reference implementation with a certified LLL normal instead, at the same theoretical exponent. Neither is a wall-clock benchmark, stronger checked cutoff, Lean proof, or solution of the unbounded question. The previous unrestricted reference exponent is 1/3 in [BATCH.md](BATCH.md); see also the endpoint-enumeration approach in [Erdős Frontier Atlas](https://github.com/techno-optimist/erdos-frontier-atlas/tree/main/certificates/erdos-366). No global optimality or priority claim is required for the displayed comparison.
