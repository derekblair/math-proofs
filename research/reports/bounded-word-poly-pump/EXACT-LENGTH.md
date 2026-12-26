# A computable rational exponent at every sufficiently large accepted length

The [companion theorem](README.md) computes a rational order for the
logarithm of the minimum positive accepting count over all lengths at
least n. Here the lower cutoff can be changed to an **exact length**
within each effectively selected eventual residue class.

Let A be a fixed ordinary epsilon-free binary NFA (the argument works
over any finite alphabet). Write m(n) for the minimum positive accepting
run count at **exactly** length n, undefined when no such word exists.
There is a computable period P such that every residue class modulo P
either eventually has no accepted lengths or has accepted words at all
sufficiently large lengths. For each eventual accepted class a, there is
a computable rational β_a∈[0,1] such that along that class

```text
Ω_A(n^β_a) ≤ 1+log₂ m(n) ≤ O_A(n^β_a log(n+2)).
```

For β_a=1 the upper bound is O_A(n); for β_a=0 it is O_A(log(n+2)).
In particular log(1+log₂ m(n))/log n converges on each eventual
accepted class, with effective rational limit. An irrational limit, or
exponent drift within these classes, is impossible. This does not give
a complete asymptotic equivalent for m(n) or decide polynomial degrees
within exponent zero. The sibling construction realizes every rational
in [0,1], so the set of possible rational limits is exact.

## Exact-length shortening with a constant factor

For a word u let R(u) be its reachable set of states. For each length j,
let S_j be the set of subsets R(u) attained by words of exactly length j,
including empty reachable sets if attained. Starting from S_0, the update
S_{j+1} = {Post_b(R) : R∈S_j, b∈Σ} is deterministic on a finite collection
of families of state subsets. Thus one can compute c≥0 and P≥1 with
S_{j+P}=S_j for all j≥c. In particular, whether an accepted word exists
is eventually periodic with this same P.

For each R∈S_c choose one fixed representative u_R of length c and
let K≥1 bound all state-run counts on these finitely many prefixes.
Take any word w of length N≥n≥c, N≡n (mod P). Split w into a prefix x
of length N−n+c and a suffix y of length n−c. Because S_{N−n+c}=S_c,
its reachable set R(x) has the representative u_R. The new word u_R y
has length exactly n. The prefix count vectors of x and u_R have
identical support; their nonzero entries are positive integers.
Coordinatewise, the vector of u_R is at most K times that of x.
Multiplying by the same nonnegative suffix-to-final column preserves
both positivity and this upper bound. Hence

```text
f(w)>0 iff f(u_R y)>0, and f(u_R y) ≤ K f(w).
```

This replaces **one prefix**, not a sequence of individual factors;
there is no compounding penalty. Its arithmetic is checked in Lean.

In an eventual accepted residue class a, let T_a(n) be the minimum
positive accepting count over all lengths N≥n with N≡a (mod P).
Choose a word attaining this positive integer minimum. The comparison
above gives for all large n≡a (mod P)

```text
T_a(n) ≤ m(n) ≤ K T_a(n).
```

Apply the companion max-plus transfer after restricting the NFA
to lengths congruent to a (a deterministic counter product preserves
the run count). The additive log error log₂ K leaves the same exponent
and gives the stated bounds on every accepted exact length.
No doubling or extrapolation from a sparse set of input lengths is
needed.

## Checks and scope

`shortening.py` computes the eventual support-set orbit and the prefix
replacements, compares exact counts on randomized longer-to-shorter
instances, and also enumerates all binary words through length eight
in each sampled automaton to check the exact-minimum inequalities.
`PrefixShortening.lean` checks the coordinate domination, suffix
dot-product bound, and equivalence of the zero-count conditions.
The orbit argument is a written finite-state proof; the rationality
transfer uses [Colcombet–Daviaud–Zuleger, MFCS 2014](https://www.irif.fr/~colcombe/Publications/MFCS14-colcombet-daviaud-zuleger.pdf).
The exact-length step was prompted by interactive Gemini 4 Neon xhigh
and independently checked. No end-to-end Lean or priority claim.
