# Exact minimum weight 46 for the full-rank eight-variable quartic divided square

Let p be a Boolean polynomial on eight binary variables. Suppose its degree-four part, viewed as an exterior form, is the divided square of a nondegenerate alternating form B. Equivalently, in symplectic coordinates its leading part is the sum of the six products of two distinct symplectic coordinate pairs. Then **p has at least 46 nonzero values**, and equality is attained by the example below. This written lemma strengthens the [quartic weight-digit argument](RANK-EIGHT-D158-QUARTIC-WEIGHT-DIGIT-RANK.md). It has not been formalized in Lean.

## Exact eight-variable lower bound

Write D_v p(x)=p(x+v)+p(x) over the binary field. For nonzero v, use symplectic coordinates with v the first vector and t=B(v,x) its partner coordinate. The derivative descends to the seven-dimensional quotient by v. Its homogeneous cubic part is t times a nondegenerate quadratic leading form on the other six variables, by contraction of the divided square. Therefore the two quadratics on t=0 and t=1 in this quotient have polar forms whose difference has rank six. Since alternating ranks are even, at least one of these polar forms has rank at least four. That quadratic has weight at least 24 on the six-cube.

For each quotient point where the derivative is one, exactly one of the two original points x and x+v belongs to the support S of p. Thus for every v≠0, at least one of the two hyperplanes B(v,x)=0 or 1 contains at least 24 points of S. If w=|S|≤42, the absolute Walsh coefficient of 1_S in every nonzero direction is at least 48−w≥6. Character orthogonality gives

`sum_(v≠0) |Σ_(x∈S) (−1)^B(v,x)|² = 256w−w².`

The left side is at least 255·36=9,180, while the right side is at most 256·42−42²=8,988. This contradiction excludes w≤42. The weight congruence w≡2 (mod 4), proved below, therefore gives w≥46. Together with the explicit weight-46 polynomial this determines the minimum exactly.

For the [43-point spectrum with rank-eight quadratic digit](RANK-EIGHT-D158-FORTY-THREE-POINTS-MANY-MINIMUM-CUTS.md), p=16z−10+2A now forces **A≥20** if the XOR point is present and **A≥28** otherwise.

## Alternative derivative-coherence bound

The following saturation argument also generalizes to other ranks. Suppose wt(p)<40. For every nonzero v, the derivative has weight at most 2 wt(p)<80. Choose symplectic coordinates in which v is the first vector, and write t=B(v,x) for its partner coordinate function. The derivative descends to the seven-dimensional quotient by v. Its leading cubic on that quotient is t times a nondegenerate quadratic leading form on the other six variables: this follows by contracting the divided square with v. Splitting the derivative on t=0 and t=1 gives two Boolean quadratics in six variables whose polar forms differ by a nondegenerate form.

If both polar ranks are positive, their even ranks sum to at least six by the rank inequality. Their two weights add to at least 16+24=40: a rank-2 quadratic on six variables has weight at least 16, rank 4 at least 24, and rank 6 at least 28, by completing squares or the quadratic Gauss sum. This would give derivative weight at least 80 on the eight-cube, because the quotient counts each value twice. Thus one polar rank is zero and the other is six. The first restriction is affine; if nonzero it has weight at least 32, again too much. Consequently D_v p vanishes identically on exactly one of the two halves, namely t=ε(v). On its other half it is a quadratic with nondegenerate polar form on the six-dimensional quotient.

Set ε(0)=0. For independent orthogonal u,v, consider the codimension-two intersection B(u,x)=ε(u), B(v,x)=ε(v). On it D_{u+v}p vanishes: D_u p and D_v p both vanish there, and translating by u preserves the v constraint. If ε(u+v) differed from ε(u)+ε(v), this intersection would lie in the nonzero half of D_{u+v}p. After quotienting by u+v it would be a five-dimensional affine hyperplane inside that half. A quadratic with nondegenerate polar form on six dimensions cannot vanish identically on such a hyperplane: its direction would be totally isotropic and therefore at most three-dimensional. This is impossible. Thus ε is additive on all orthogonal pairs, including the trivial dependent cases.

Such an ε is either linear or a quadratic with polar form B. To see this, split into four orthogonal symplectic planes. Additivity across planes expresses ε as the sum of its four plane functions, each a linear form plus a scalar multiple of the product of the two plane coordinates. For distinct planes i,j, apply additivity to the orthogonal pair e_i+e_j, f_i+f_j. The two product coefficients must be equal. Hence either all are zero or all are one.

If ε is linear, choose x₀ with B(v,x₀)=ε(v) for all v, using nondegeneracy. Then p(x₀+v)=p(x₀) for all v, contradiction. If ε is quadratic with polar form B, any two points x,y with ε(x)=ε(y) have B(x+y,x)=ε(x+y). The derivative condition gives p(x)=p(y). Therefore p is constant on each level of ε and so has degree at most two, another contradiction. We have proved wt(p)≥40.

Finally wt(p)≡2 (mod 4). Expanding the XOR of its monomials as an integer sum modulo four, individual monomial contributions are multiples of sixteen. Among pairs only unions covering all eight coordinates can survive; only quartic pairs can have that union. In the symplectic form above there are three complementary pairs, each contributing −2 modulo four. Higher products contribute multiples of four. This gives the claimed lower bound 42.

Related prior computation: [Langevin and Leander classify the quartic leading forms](https://langevin.univ-tln.fr/project/quartics/), and [Markov and Borissov compute coset weight enumerators](https://arxiv.org/abs/2309.10462) in their fourth-order Reed–Muller weight-distribution calculation. [Gao, §5](https://globals.ieice.org/en_transactions/fundamentals/10.1587/transfun.2025EAP1015/_f) reports having computed the third-order nonlinearity of all 999 eight-variable quartic classes; that computation covers this class, although its individual value is not listed in the cited display. This note supplies a direct proof and an explicit witness rather than claiming this value as a new discovery.

## Higher rank and an explicit eight-variable example

The same argument gives a uniform bound. In n binary variables, suppose the quartic part is the divided square of an alternating form of rank 2r, with r≥3. Then

`wt(p) ≥ 2^(n−2r) · (3·2^(2r−4) − 2^(r−1)).`

Restrict to any translate of the 2r-dimensional active space complementary to the radical. Its quartic leading part is unchanged. For a nonzero direction in that space, the two quotient halves have quadratics on 2s variables, where s=r−1, and their polar ranks 2a and 2b satisfy a+b≥s. If both are positive, their total weight is at least 2^(2s−1)(2−2^(−a)−2^(−b)) ≥ 3·2^(2s−2)−2^s. The last inequality follows by maximizing the sum of two powers at a=1,b=s−1. If one is affine but nonzero, the total weight is at least 2^(2s)−2^(s−1), also above that threshold. Below the displayed bound, every derivative therefore has a zero half. The coherence proof applies unchanged: the incompatible intersection would give an isotropic hyperplane of dimension 2s−1>s in a nondegenerate space of dimension 2s. Count the disjoint active-space translates to get the factor outside the parentheses.

For eight variables, put yᵢ=x₂ᵢ₋₁x₂ᵢ for 1≤i≤4. A polynomial with the required leading form and weight 46 is

`Σ_(i<j) yᵢyⱼ + x₅x₆x₈ + x₁x₃x₄`

over the binary field. Direct evaluation at all 256 points gives weight 46. Thus the minimum weight in this fixed eight-variable quartic coset of RM(3,8) is **46**. This determines the distance of one quartic coset, not the covering radius of RM(3,8) or the original Boolean nonlinearity problem.

The exact eight-variable argument also gives a second, often stronger general estimate. On a full-rank 2r-dimensional active slice, set N=2^(2r), t=⌊r/2⌋ and U=2^(2r−3)(1−2^(−t)). The two quadratic polar ranks in the derivative quotient sum to at least 2(r−1), so one has rank at least 2t. Each nonzero direction therefore has a half whose support size is at least U. If w<2U, Walsh orthogonality gives

`(N−1)(2U−w)² ≤ w(N−w).`

If w≥2U the half-support bound already gives at least the smaller root of that inequality. The resulting lower bounds before using weight congruences are 43, 180 and 870 in dimensions 8, 10 and 12. For a form with a radical, apply the bound separately on each active affine slice, then sum. This estimate and the coherence estimate may be combined by taking their maximum.
