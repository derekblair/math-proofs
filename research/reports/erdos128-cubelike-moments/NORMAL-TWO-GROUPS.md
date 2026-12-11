# Normal Cayley graphs on 2-groups: when the spectral cut is exact

**Written proof.** The group-theoretic and graph reductions have not been checked
in Lean or independently reviewed. This is a sufficient condition for Erdős
Problem 128, not a proof for arbitrary triangle-free graphs.

## A flat eigenvector from a monomial representation

Let G be a nontrivial finite group and S a conjugation-invariant,
inverse-closed subset excluding the identity. Write N=|G|, d=|S|,
and A for the symmetric adjacency operator A f(g)=Σ_{s∈S}f(gs).
Suppose a least-eigenvalue irreducible complex representation has the form
Ind_H^G θ where θ is a one-dimensional character of a subgroup H and
θ(H)⊆{1,-1,i,-i}. If d>0 the least eigenvalue λ is negative
(the trace is zero and d>0), hence this representation is nontrivial.

In the standard coset basis of the induced representation ρ, every
ρ(g) is a monomial matrix with its nonzero entries in {1,-1,i,-i}.
Fix a coset basis vector e, and use the complex-linear functional L
which sums all coordinates. The function F(g)=L(ρ(g)e) takes values
in those same four phases, since the input has exactly one nonzero
coordinate after applying ρ(g). The operator Σ_{s∈S}ρ(s) is central,
hence scalar on ρ by Schur's lemma. Its scalar is λ: for the regular
representation the blocks are exactly these irreducibles with multiplicity,
and the assumption chooses a least block. Inverse closure ensures
the scalar is real (alternatively A is real symmetric). Thus
A F(g)=L(ρ(g)(Σ_s ρ(s))e)=λF(g).

Set f(g)=Re F(g)+Im F(g). It is a real eigenvector with values
+1 or -1 everywhere. Since λ≠d and A1=d1, it is orthogonal to
the constant vector, so its positive set H₊ has exactly N/2 vertices.
Expanding 1_{H₊}=(1+f)/2 gives

    e(H₊) = 1/2 · 1_{H₊}ᵀ A 1_{H₊} = N(d+λ)/8.

For any other half, replace f by its balanced sign and use the
Rayleigh lower bound fᵀAf≥λN. Consequently this is the **exact**
minimum, not just an estimate from a rounded cut. Nonempty graphs
satisfying the hypothesis necessarily have even N. For empty graphs
of even order the same formula with d=λ=0 is immediate.

## All finite 2-groups if the least eigenvalue is rational

The fourth-root restriction can be removed when the least eigenvalue
is rational and the inducing character has order q=2^k with k≥1.
For each odd j, the induced representation of θ^j has matrices
obtained by applying ζ_q↦ζ_q^j to the entries of ρ(g), so its scalar
for Σ_sρ(s) is the Galois image of λ, which equals λ. Its coefficient
in the same coset basis is F(g)^j. Let h(ζ_q^a) be +1 for
0≤a<q/2 and −1 for q/2≤a<q. The identity h(−z)=−h(z)
implies that its Fourier expansion on the roots of unity has
zero coefficients at all even frequencies. Therefore h(F(g))
is a linear combination of the eigenfunctions F(g)^j, j odd,
and so is itself a real λ-eigenfunction with all values ±1.
If q=1 the only induced irreducible of this form is trivial
(the induced permutation representation has a constant invariant
vector), which cannot be a least block of a nonempty graph.

Every finite 2-group is supersolvable, so the monomial theorem
gives such an inducing character for every nontrivial irreducible.
Thus the spectral lower bound for a half is always attained for
a normal Cayley graph on a finite 2-group if the least eigenvalue
is rational. In particular this holds when the spectrum is integral.
For example, if S is also closed under the operation s↦s^j for each
odd j, the scalars are fixed by every Galois automorphism of the
2-power cyclotomic field of the group exponent: character values
transform by χ(s)↦χ(s^j), and the power map permutes S. This
sufficient condition holds in arbitrary finite 2-groups, of
unbounded exponent. Integrality is not assumed in the separate
fourth-root argument.

## All finite groups of exponent dividing four

Any nontrivial finite such group has order a power of two by Cauchy's
theorem, hence is supersolvable (induct on order using a central
subgroup of order two). By Blichfeldt's monomial theorem, every
complex irreducible is induced from a linear character of a subgroup.
As each element has order dividing four, every such character
takes only fourth-root values. See [Serre, §6, Theorem 3′](https://www.college-de-france.fr/media/jean-pierre-serre/UPL3821667391778701726_6___Bounds_for_the_orders.pdf#page=12)
for the monomial theorem. The argument therefore applies to all
normal Cayley graphs on these groups, including nonabelian ones.
In the abelian case every Cayley graph is normal, so this includes
all abelian groups of the form C₄^a × C₂^b.

More generally one needs just one least-eigenvalue block satisfying
the fourth-root induction hypothesis, not exponent four for every
element of G. Normality is used for the central scalar argument;
it is not lawful to drop it and assume the same flat eigenvector
when the convolution matrix is not scalar.

## Sparse-half bound

Now suppose the graph is triangle-free. The bound in
[Balogh–Clemen–Lidický–Norin–Volec, Theorem 1.6](https://arxiv.org/html/2204.00093v4#Thmtheorem1.6)
gives d+λ≤15N/94, so the exact half has at most
15N²/752<N²/50 edges (750<752). The paired matrix inequality in
[REGULAR-MATRIX-TRANSFER.md](REGULAR-MATRIX-TRANSFER.md)
is a self-contained route to the required weaker d+λ<4N/25
and does not rely on flag algebra. The stronger d+λ≤7N/50
stated in the recent [Cai–Chen–Zhang preprint](https://arxiv.org/abs/2610.14503)
would improve the half bound to 7N²/400. No claim of family-wide
optimality for either universal upper-bound coefficient is made.
The one-vertex group is trivial for the floor-half convention.

The extension here is the flat least-eigenvector rounding by
monomial phases and rational Galois orbits, not a new spectral bound. A primary-source search
for this exact consequence did not locate a matching statement;
this is not a priority claim.

## Integer replay

Run `node check-normal-two-groups.mjs`. The exact replay examines
all 613 nonempty triangle-free normal connection sets of D8 × C4,
5,958 triangle-free sampled normal sets of D8 × D8 (counting repeated
draws), and every nonempty triangle-free inverse-, conjugacy-, and
odd-power-closed set of the dihedral groups of orders 16, 32, 64, 128
(8, 9, 10, 11 sets respectively). Here D8 is the dihedral group of
order eight. It checks 155,331 pairs of connection set and nontrivial
block, testing balance, the full integer adjacency equation at
every group element, and the exact induced edge count. The character
table calculations only parameterize the fixtures, not the general proof.

The D8 × D8 fixture with S=[4,6,5,7,8,24,17,19,18,32,48] is connected
and triangle-free (encode r^a s^b by a+4b in each D8, using the
second coordinate as the high three bits). Its least eigenvalue
is −7, whereas all one-dimensional blocks have eigenvalues ≥−5.
It is not bipartite because −7>−11. The half from the two-dimensional
block has exactly 32 edges, compared with at least 48 if one restricts
to one-dimensional characters. Thus nonabelian blocks can genuinely
matter even on connected, nonbipartite instances.
