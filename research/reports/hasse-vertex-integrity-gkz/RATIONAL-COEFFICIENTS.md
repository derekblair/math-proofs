# Exact arbitrary multivariate rational coefficients and Parikh counts

## Statement and context

**Theorem.** Let P,Q be explicit sparse multivariate polynomials over
the rationals, with Q(0) nonzero. The exact Taylor coefficient
[x^b] P/Q can be computed deterministically in

```
    f(d, degree Q) · poly(1 + |b|_1, encoded size(P,Q,b))
```

bit time, where d is the number of variables, the index b is any
nonnegative multi-index, and the polynomial exponent is absolute.
No positivity, smooth-point, diagonal, unimodularity or generic
weight restriction is imposed. The numerator degree is not a
parameter. Equivalently the index is treated as unary size for this
bound. We do not claim time polynomial in the **binary** index; even
the output can have exponentially many bits in that encoding.

The direct coefficient recurrence can visit the down-box of size
product_i (b_i+1), giving a parameter-dependent exponent. The
Frobenius/Cartier reduction used below is standard; see
[Rowland–Yassawi](https://arxiv.org/abs/1310.8635).
The step here is evaluating the lifted fibre at varying, possibly
large primes without traversing that box or expanding an entire
polynomial power. [Bostan–Lairez–Salvy](https://doi.org/10.1016/j.jsc.2016.04.002)
give diagonal/constant-term methods for multiple binomial sums; the
index here is arbitrary and no direction is treated as a parameter.
This proof only compares to the explicit full-box baseline and does
not claim priority or a universally fastest algorithm. Targeted
primary-source/index queries were run 2026-11-30 UTC; direct Google
retrieval failed.

## The fixed fibre and the small box

Normalize Q(0)=1 by dividing both P and Q. Let p be a prime exceeding
each coordinate of b and not dividing any input denominator after
that normalization. In characteristic p we have

```
          (P/Q) Q(x^p) = (P/Q) Q(x)^p = P Q(x)^(p−1).
```

The constant term of Q(x^p) is one, and every other monomial has
some coordinate at least p. Consequently the b coefficient on the
left is exactly [x^b] P/Q. This step is verified by
[SmallBoxFrobenius.lean](SmallBoxFrobenius.lean) for arbitrary
multivariate formal series F satisfying FQ=P over ZMod p.

Write Q=∑_α q_α x^α, including α=0. Construct A with columns
a_α=(α,1), and use the same A for all primes and all numerator
monomials. For α with q_α cast to F_p, the multinomial theorem
and Wilson give

```
   [x^γ] Q^(p−1)
       = (p−1)! ∑_(A u=(γ,p−1)) ∏_α q_α^u_α/u_α!
       ≡ −Z_A((γ,p−1);q)                       modulo p.
```

All occupancies are at most p−1. The rational calculation with
integer representatives of q therefore has a denominator prime to p,
even if the internal row forcing used a pivot divisible by p.
One reduces only the completed exact fibre answer. Negative coordinates
of γ contribute zero. Sum over the explicitly given monomials of P
by taking γ=b−α and multiplying by the coefficient of that monomial.

The nonnegative lifted A may not be normal. The
[zero-weight saturation lemma](SATURATION.md) handles it without
assuming a positive path in the original semigroup. This is necessary
even for some very sparse denominators: (1,2) is in the cone and
ambient column lattice of (0,1),(2,1),(3,1), but not in their
semigroup. A finite list of added columns with target weight zero
keeps this fibre zero. Fixed d and degree Q bound the entire
configuration and the uniform moment depth; each margin has total
mass at most |b|_1+p−1.

## Exact signed reconstruction

Find any positive integer D clearing every denominator of P and Q.
Put P'=DP, U'=D(1−Q), and N=|b|_1. Only terms through index N
in the geometric expansion can contribute. Hence

```
  D^(N+1) [x^b] P/Q
    = [x^b] P' ∑_(r=0)^N D^(N−r) (U')^r   ∈ Z,
  |D^(N+1) [x^b] P/Q|
    ≤ ||P'||_1 (D+||U'||_1)^N.
```

The second line follows by the coefficient triangle inequality,
submultiplicativity of the monomial l1 norm, and binomial coefficients
being at least one. The bound and scale have polynomial bit length.
Only primes p dividing D are excluded, at most floor(log_2 D) distinct
primes. A polynomial cutoff in N and encoded input size contains
enough primes greater than max b_i by prime density. Deterministic trial
division is sufficient at this cutoff. Multiply each coefficient
residue by the scale mod p, reconstruct the unique signed numerator
once the modulus exceeds twice the bound, and divide by the scale.
This is exact without guessing signs, sparsity, or small denominators.

## Application: exact regular-language Parikh counts parameterized by states

**Corollary.** Given an explicitly tabulated DFA or NFA with s states
and an arbitrary finite alphabet, the number of distinct accepted
words with prescribed letter counts and total length N is computable in
f(s)·poly(1+N,input bit length) deterministic bit time, even when the
alphabet size is not a parameter. Exact lexicographic ranking and
unranking and uniform generation have the same parameter bound
(up to a polynomial factor, with fair random bits for sampling).

For DFA let two letters be equivalent when they have the same
partial transition function on states. There are at most (s+1)^s
types. Drop letters with quota zero and sum the quotas of each type.
A word of types determines the run, independent of the occurrences'
assignment to original letters. Each accepted word of types
expands in the product of the per-type multinomial numbers of ways,
since each assignment to those positions yields a distinct word.
The compressed automaton has fixed-parameter alphabet size.

If M(x) is its adjacency matrix (each directed transition contributes
its type variable) and f is the indicator vector of final states,
then the series of accepted words from the start is the start
component of (I−M(x))^(-1) f. Cramer's rule gives a rational P/Q with
Q(0)=1, numerator and denominator degrees at most s, and fixed-parameter
construction time. Its prescribed coefficient counts type words
exactly. For an NFA, first determinize including epsilon closure when
necessary. This preserves **distinct words**, not numbers of accepting
runs. The resulting number of states is at most 2^s, and building
the tabulated transitions costs only a fixed-parameter factor times
the input length. Rank and unrank by the count of each feasible next
letter while updating the current state and decrementing that letter's
quota. A uniform integer rank gives exact sampling.

The direct prescribed-count product automaton for fixed alphabet is
described in [Haase–Kiefer–Lohrey, MFCS 2017](https://www.cs.ox.ac.uk/people/christoph.haase/home/publication/hkl-17-b/hkl-17-b.pdf).
It keeps a state for each count vector in the down-box. The new
parameter conclusion here depends on the absolute exponent and
transition-type compression; it is not a claim about the same
authors' binary-index comparison problem.

## Verification

The verifier records pinned Lean proofs of the small-box identity,
155 exact signed rational comparisons against independent coefficient
DP, a genuine zero-weight saturation hole, and small end-to-end
rational transport instances. A separate replay compares 140 DFA
counts against an uncompressed letter-count DP (69 actually merged
positive-quota letter classes) and calls the rational backend on an
actual DFA fixture. These are exact checks and a runnable reference,
not a practical high-dimensional performance benchmark. The GKZ
transport, CRT bit bound, automata reduction and entire FPT theorem
are written, not end-to-end Lean-formalized.

A separate [single-last-marker quotient report](MODULAR-WIDTH.md)
illustrates an alternative proof for the already-filed modular-width
counting result. Unlike the rational-coefficient/automata result, it
is a cross-check on an existing conclusion, not an additional
claimed breakthrough.
