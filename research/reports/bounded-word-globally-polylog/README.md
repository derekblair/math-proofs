# Logarithmic loss even under globally polynomial NFA ambiguity

For every pair of integers a>b≥2 there is a fixed ordinary binary NFA
with no ε moves or parallel transitions whose **maximum** accepting
run count at length n is Θ(n^max(a,2b−1)), but whose **minimum positive**
run count at exact length n is

```text
m(n) ∼ (a/b)^(b−1) n^b / (ln n)^(b−1).
```

Thus the logarithmic slack in the [polynomial minimum classification](../bounded-word-polynomial-classification/)
is necessary even when *all* accepted words have polynomially many
runs. For a=3,b=2 the global maximum is cubic and the minimum is
asymptotic to 3n²/(2 ln n). This does not decide whether log loss
already occurs under a quadratic global maximum.

## Literal score and ambiguity bounds

Valid binary words are 0^(s₁)1 ··· 0^(s_K)1, all s_i≥1. The count is

```text
K^a + Σ_{i=1}^K i^(b−1) s_i^b .
```

One branch assigns a labeled slots to the K block delimiters, allowing
multiple slots per delimiter. A finite mask records assignments and
must be full at the end. Another branch chooses a scored block i,
assigns b−1 labeled slots to the first i block starts (including its
own), and assigns b slots to its zero positions. Finite masks suffice.
On the first zero a branch may allocate anchor slots to that start
and choose it as scored when the anchor mask is full. Counting choices
gives the factor i^(b−1), with exactly s_i^b assignments for the local
slots. Transitions occur on literal input letters; alternative choices
have distinct target masks or distinct modes. Invalid syntax,
unfinished selections and partial masks do not accept.

The total size of blocks plus delimiters is n. Since K≤n and each weight
i^(b−1)≤n^(b−1), the count is O(n^a+n^(2b−1)) on every word. Taking
K linear in n gives the a power, and a linear K with a large last
block gives the 2b−1 power. These words exist at every sufficiently
large length. Choosing one positive block also shows no large
length is missing.

## Harmonic minimal profile

At fixed K, weighted Hölder gives
`Σ i^(b−1)s_i^b ≥ (n−K)^b/H_K^(b−1)`,
where H_K=Σ_{i≤K}1/i. Equality in the continuous relaxation uses the
profile s_i=(n−K)/(i H_K). When K is a fixed power of n less than
one times a log factor, the smallest such s_i tends to infinity.
Round them by at most one each, preserving their total, to match
the relaxed lower bound to relative error O(K H_K/n).

Choose K of order (n/ln n)^(b/a). Then K^a is lower order than
n^b/(ln n)^(b−1), and H_K∼(b/a)ln n. This gives the upper bound in
the theorem. For any optimum its K^a is at most that upper bound,
which forces K=o(n) and ln K≤(b/a+o(1))ln n. Weighted Hölder now
gives the reverse inequality and the leading coefficient.

## A sharper term and the optimizing block count

Let t=ln n, ρ=b/a, K₀=(n/t)^ρ, B=n^b/(ρt)^(b−1),
and let γ_E be Euler's constant. Define κ=[(b−1)/(a ρ^b)]^(1/a).
In fact every minimizing K satisfies K∼κK₀, and

```text
m(n)/B = 1 + [
   (b−1) ln t + ρ^(b−1)κ^a − (b−1)(ln κ+γ_E)/ρ
 ] / t + o(1/t).
```

For details, the test choice K≈K₀ sharpens the leading upper
bound to B(1+O(ln t/t)). At an optimum the baseline implies
K≤O(K₀ t^(1/a)), and Hölder plus that sharper upper bound
implies ln K≥ρt−O(ln t). Write K=K₀ x so |ln x|=O(ln t).
Throughout this range, integer rounding of the continuous
profile has relative error O(Kt/n)=o(1/t), and the lost K
delimiters change n^b by the same smaller order. Uniformly,
H_K=ρt−ρ ln t+ln x+γ_E+o(1). Expanding the harmonic term
and adding the exact baseline gives the displayed expansion
with κ replaced by x and uniform o(1/t) error. The
x-dependent expression diverges as x tends to zero or infinity;
its derivative vanishes only at κ and changes from negative
to positive there. Since the grid spacing 1/K₀ tends to zero,
minimizers converge to κ, giving the claimed refinement.

## Evidence and scope

Literal ordinary-binary NFAs and weighted composition optima were
checked by two separate implementations. Lean checks the weighted
Cauchy inequality for the b=2 example. The general asymptotics,
including the second term, are written proofs. Independently,
interactive Gemini 4 Neon xhigh found a different globally
polynomial log-loss mechanism and the same cubic-versus-quadratic
boundary question. No end-to-end Lean or first-publication claim.
For the classical maximum-ambiguity and regular marked-tuple notions,
see [Weber–Seidl](https://www2.in.tum.de/bib/files/Weber91Degree.pdf)
and [Kreutzer–Riveros](https://www.cs.ox.ac.uk/people/cristian.riveros/papers/lics13.pdf).
