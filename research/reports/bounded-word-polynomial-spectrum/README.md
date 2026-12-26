# Every rational polynomial degree for minimum positive NFA ambiguity

For every rational α≥1 there is an ordinary single-start binary NFA with
no ε moves or parallel transitions, accepting at every sufficiently large
bit length n, whose least positive number of accepting runs is asymptotic
to c n^α for an explicit positive c. The automaton is polynomially
ambiguous even in the ordinary maximum-count sense.

For every fixed rational α>1 the best exponent attainable by a fixed
periodic witness in these examples can be made arbitrarily larger than α.
More generally, the examples have no infinite regular sublanguage on
which the run count is uniformly O(n^β) for any β smaller than the best
periodic exponent. Thus the fixed-period witnesses from the [coarse
classification](../bounded-word-poly-pump/) need not realize the optimal
power. This is a realization theorem, not a converse classification of
polynomial exponents. The coarse classification's linear lower bound
does rule out positive exponents strictly between zero and one.

## Construction and exact leading coefficient

Take an ordered rooted tree of fixed height r, all leaves at depth r and
all internal arities positive. Encode the tree with an open and close
token for each internal node, and one leaf token. Bounded tree depth
makes syntax a finite-state condition. Choose positive integers q_l≥2,
for internal level l−1. The automaton chooses exactly one internal node,
then assigns q_l labeled slots to its immediate children, allowing
several slots to select the same child. At each immediate child start
choose a subset of the still unassigned slots; at the chosen node's
close require that all slots were placed. This gives exactly k^q_l
runs on a chosen node with k children. The overall run count is the
sum of these arity powers over all internal nodes. For each departure
state and child token, different choices give different next masks,
and choosing the node introduces distinct control states. All tree
syntax is deterministic, so this is an ordinary finite-state NFA, with
no additional parse counts.

Use bit codes 00,01,10 for the three tokens. A fresh accepting state
allows one optional terminal zero after a complete parse. There is no
outgoing token transition from a completed parse, and partial tokens
never accept, so there is neither ambiguity of decoding nor extra runs.
Thus the bit-length n minimum is the token-length floor(n/2) minimum.
All sufficiently large token lengths occur (e.g. one internal node
per level and arbitrarily many leaves at the bottom). The total run
count at token length m is at most m^(max q_l): the sum of all arities
is the tree's number of edges, at most m, and the maximum exponent
bound follows by superadditivity of integer powers.

Let N_l be the number of nodes at level l, N_0=1, with L=N_r leaves.
By convexity the sum of arity powers at level l−1 is at least
A_l=N_l^q_l/N_(l−1)^(q_l−1). Define

```text
θ_l = 1−1/q_l,
w_l = (1/q_l) ∏_{j>l} θ_j,
W = Σ_l w_l = 1−∏_l θ_l,
α = 1/W, λ_l = w_l/W, C = ∏_l λ_l^(−λ_l).
```

Since A_l^(1/q_l)=N_l/N_(l−1)^θ_l, the powers telescope:
∏ A_l^w_l=L. Weighted AM–GM on A_l/λ_l yields total score at
least C L^α. If α=a/b>1 with integers a>b>0, take the consecutive
q_l=a−b+1,…,a. Then ∏θ_l=(a−b)/a, giving α exactly. For α=1,
a two-state unary automaton with both selfloops and one forward
edge has exactly n runs at length n (use only bit 0).

For an upper bound at every sufficiently large token length m, first
make real levels with N_0=1 and A_l=λ_l C m^α. The product identity
makes the resulting N_r equal to m. The intermediate
N_l has order m^β_l, where β_l=α(1−∏_{j≤l} θ_j); these exponents
strictly increase and are below 1 through l=r−1. Round those
intermediate levels to integers and set the actual leaf count to
m−2Σ_(l<r) N_l, a positive integer asymptotic to m. Distribute each
level evenly across its parents. Ratios of successive levels tend
to infinity, so the rounded costs are (1+o(1))A_l, giving
(1+o(1)) C m^α. Conversely, a minimizing tree has cost O(m^α).
Repeatedly using A_l≤cost shows N_l≤cost^(1−∏_{j≤l}θ_j), so its
intermediate levels are also sublinear and its leaf count is
m−o(m). Weighted AM–GM gives the matching leading constant.
The leading bit-length coefficient is C·2^(−α).

For q=(2,2) the cost is exactly K²+Σ_i s_i² on K nonempty
blocks with leaf sizes s_i. This gives exponent 4/3 and coefficient
3/4 in bit length.

## Periodic witnesses cannot generally attain the optimum

In a fixed-period word x v^k y, align repetitions with two-bit token
boundaries: for odd |v| use a doubled period, and shift the start by
at most one bit away from the visible boundary if needed. Along an
arbitrarily long token-aligned repeated interior, the repeated token
block must have net depth change zero, since tree depth is bounded.
Rotate the repeat to a point of minimum depth. Its stack depth never
drops below that minimum throughout the periodic interior. The depth
cannot be zero in a long valid repeated interior because only one
root is allowed. Therefore one parent at the minimum depth persists
throughout the interior. Each nonempty period contains an immediate
child event for that parent: an opening if the depth ever increases,
or a leaf event otherwise. The parent's arity grows linearly in k,
and the score is Ω(n^min_l q_l).

Conversely choose a level attaining q_min, make the other nodes unary
except for one chosen parent at that level, and repeat a fixed unary
child subtree there. All other costs are O(n), so this gives an actual
periodic family with count Θ(n^q_min). The lower bound holds also for
any fixed bounded expression with finitely many starred words:
one repeated block must contribute a linear fraction of total length,
and the same minimum-depth argument applies inside it. An infinite
regular sublanguage always contains some infinite fixed-period
family, giving the asserted obstruction. For fixed α=a/b>1,
replace a,b by t a,t b in the construction. This preserves α but
raises q_min=t(a−b)+1 without bound.

## First correction for nondecreasing q_l

If r≥2 and q_l are nondecreasing, write Δ=1−β_(r−1) and
κ=(λ_r C)^(−1/(q_r−1)). The minimum token score is

```text
C m^α − 2 α C κ m^(α−Δ) + o(m^(α−Δ)).
```

In the balanced upper construction, N_(r−1) is asymptotic to
κ m^(1−Δ), and all previous levels are of smaller order. Consecutive
increments of β_l strictly decrease (q_l are nondecreasing), so
intermediate rounding errors are O(m^(−β_1))=o(m^−Δ) relative to
their respective level costs. Even distribution of the integer
children has relative error O(m^(−2Δ)): Taylor's linear deviations
sum to zero, and the smallest degree is of order m^Δ.
The leaf deficit is 2κ m^(1−Δ)+o(m^(1−Δ)); it changes only the last
level's first-order continuous cost. As q_r λ_r=α, the displayed
coefficient follows.

For a minimizing tree, leading optimality implies
A_l/(λ_l C L^α)→1 for every l: their weighted product is one and
weighted arithmetic mean tends to one, with terms bounded away from
zero and infinity by the positive fixed weights. Thus its
N_(r−1) is asymptotic to the same κ m^(1−Δ); the earlier levels are
again lower order. Applying the AM–GM lower bound C L^α with that
leaf deficit matches the correction. In q=(2,2), equivalently the
binary minimum is (3/4)n^(4/3)−2n+o(n).

## Evidence and limits

Lean checks the integer-power certificate implied by the per-level
budget inequalities, including the 4/3 exponent:
`N_r^(∏q_l) ≤ cost^(∏q_l−∏(q_l−1))`.
The syntax, sharp constants and asymptotic proof are written.
The JavaScript replay compiles literal binary transition sets; the
separate Python replay uses a different state representation and
its own exact block-composition checks. This is distinct from the
max-plus log-count exponent, which is zero in the whole polynomial
regime. No end-to-end Lean or first-publication claim.

The standard maximum-ambiguity comparison is
[Weber–Seidl](https://www2.in.tum.de/bib/files/Weber91Degree.pdf);
the logarithmic-tail comparison uses
[Colcombet–Daviaud–Zuleger](https://www.irif.fr/~colcombe/Publications/MFCS14-colcombet-daviaud-zuleger.pdf).
The indexed primary-source pass did not establish priority, and a direct
live Google result page was unavailable.

In a separate interactive peer pass, Gemini 4 Neon xhigh independently
derived a bounded-tree construction with binomial arity costs and the
same fractional-exponent mechanism. The slots-with-repetition
construction here instead has the exact positive monomial costs;
its sharp leading and correction constants were checked separately.
