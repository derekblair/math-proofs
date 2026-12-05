# Weight at least 42 for the full-rank quartic divided square

Let p be a Boolean polynomial on eight binary variables. Suppose its degree-four part, viewed as an exterior form, is the divided square of a nondegenerate alternating form B. Equivalently, in symplectic coordinates its leading part is the sum of the six products of two distinct symplectic coordinate pairs. Then **p has at least 42 nonzero values**. This written lemma strengthens the [quartic weight-digit argument](RANK-EIGHT-D158-QUARTIC-WEIGHT-DIGIT-RANK.md). It has not been formalized in Lean.

Write D_v p(x)=p(x+v)+p(x) over the binary field. Suppose wt(p)<40. For every nonzero v, the derivative has weight at most 2 wt(p)<80. Choose symplectic coordinates in which v is the first vector, and write t=B(v,x) for its partner coordinate function. The derivative descends to the seven-dimensional quotient by v. Its leading cubic on that quotient is t times a nondegenerate quadratic leading form on the other six variables: this follows by contracting the divided square with v. Splitting the derivative on t=0 and t=1 gives two Boolean quadratics in six variables whose polar forms differ by a nondegenerate form.

If both polar ranks are positive, their even ranks sum to at least six by the rank inequality. Their two weights add to at least 16+24=40: a rank-2 quadratic on six variables has weight at least 16, rank 4 at least 24, and rank 6 at least 28, by completing squares or the quadratic Gauss sum. This would give derivative weight at least 80 on the eight-cube, because the quotient counts each value twice. Thus one polar rank is zero and the other is six. The first restriction is affine; if nonzero it has weight at least 32, again too much. Consequently D_v p vanishes identically on exactly one of the two halves, namely t=ε(v). On its other half it is a quadratic with nondegenerate polar form on the six-dimensional quotient.

Set ε(0)=0. For independent orthogonal u,v, consider the codimension-two intersection B(u,x)=ε(u), B(v,x)=ε(v). On it D_{u+v}p vanishes: D_u p and D_v p both vanish there, and translating by u preserves the v constraint. If ε(u+v) differed from ε(u)+ε(v), this intersection would lie in the nonzero half of D_{u+v}p. After quotienting by u+v it would be a five-dimensional affine hyperplane inside that half. A quadratic with nondegenerate polar form on six dimensions cannot vanish identically on such a hyperplane: its direction would be totally isotropic and therefore at most three-dimensional. This is impossible. Thus ε is additive on all orthogonal pairs, including the trivial dependent cases.

Such an ε is either linear or a quadratic with polar form B. To see this, split into four orthogonal symplectic planes. Additivity across planes expresses ε as the sum of its four plane functions, each a linear form plus a scalar multiple of the product of the two plane coordinates. For distinct planes i,j, apply additivity to the orthogonal pair e_i+e_j, f_i+f_j. The two product coefficients must be equal. Hence either all are zero or all are one.

If ε is linear, choose x₀ with B(v,x₀)=ε(v) for all v, using nondegeneracy. Then p(x₀+v)=p(x₀) for all v, contradiction. If ε is quadratic with polar form B, any two points x,y with ε(x)=ε(y) have B(x+y,x)=ε(x+y). The derivative condition gives p(x)=p(y). Therefore p is constant on each level of ε and so has degree at most two, another contradiction. We have proved wt(p)≥40.

Finally wt(p)≡2 (mod 4). Expanding the XOR of its monomials as an integer sum modulo four, individual monomial contributions are multiples of sixteen. Among pairs only unions covering all eight coordinates can survive; only quartic pairs can have that union. In the symplectic form above there are three complementary pairs, each contributing −2 modulo four. Higher products contribute multiples of four. This gives the claimed lower bound 42.

## Consequence for the 43-point spectrum

In the [remaining minimum-seventeen case](RANK-EIGHT-D158-FORTY-THREE-POINTS-MANY-MINIMUM-CUTS.md), the quartic digit has weight 16z−10+2A, with z the XOR-membership indicator and A the minimum-cut multiplicity. When the quadratic weight digit has polar rank eight, the new bound forces **A≥18** if the XOR point belongs to the spectrum and **A≥26** otherwise. These are necessary conditions, not a solution of the 43-point case or of the original Boolean nonlinearity problem.

Related prior computation: [Langevin and Leander classify the quartic leading forms](https://langevin.univ-tln.fr/project/quartics/), and [Markov and Borissov compute coset weight enumerators](https://arxiv.org/abs/2309.10462) in their fourth-order Reed–Muller weight-distribution calculation. This note is a short direct argument; it makes no priority or sharpness claim.

## Higher rank and an explicit eight-variable example

The same argument gives a uniform bound. In n binary variables, suppose the quartic part is the divided square of an alternating form of rank 2r, with r≥3. Then

`wt(p) ≥ 2^(n−2r) · (3·2^(2r−4) − 2^(r−1)).`

Restrict to any translate of the 2r-dimensional active space complementary to the radical. Its quartic leading part is unchanged. For a nonzero direction in that space, the two quotient halves have quadratics on 2s variables, where s=r−1, and their polar ranks 2a and 2b satisfy a+b≥s. If both are positive, their total weight is at least 2^(2s−1)(2−2^(−a)−2^(−b)) ≥ 3·2^(2s−2)−2^s. The last inequality follows by maximizing the sum of two powers at a=1,b=s−1. If one is affine but nonzero, the total weight is at least 2^(2s)−2^(s−1), also above that threshold. Below the displayed bound, every derivative therefore has a zero half. The coherence proof applies unchanged: the incompatible intersection would give an isotropic hyperplane of dimension 2s−1>s in a nondegenerate space of dimension 2s. Count the disjoint active-space translates to get the factor outside the parentheses.

For eight variables, put yᵢ=x₂ᵢ₋₁x₂ᵢ for 1≤i≤4. A polynomial with the required leading form and weight 46 is

`Σ_(i<j) yᵢyⱼ + x₅x₆x₈ + x₁x₃x₄`

over the binary field. Direct evaluation at all 256 points gives weight 46. Thus in eight variables the minimum weight in this fixed quartic coset of RM(3,8) is **either 42 or 46**, using the congruence above. The example does not decide which.
