# The exact heterogeneous pure-state threshold

In the ideal [pure-phase disclosure model](../pq-sequential-pure-disclosure/SEQUENTIAL.md),
n independent uniform bits are recorded in pure-state pairs with
arbitrary, not necessarily equal, overlaps c_i∈[0,1]. The receiver
can perform joint quantum processing and adaptively request t
distinct bits, choosing later indices after earlier values if desired.
Assume every t-subset is allowed. Then perfect identification of the
remaining bits is possible **if and only if**

```text
∏ᵢ (1+cᵢ) ≤ 2^t .
```

This settles the intermediate unequal-overlap case left open in the
earlier report. The theorem is for an abstract ensemble, not any
particular encryption protocol, mixed-state system or deployed KEM.

For any pure binary phase ensemble, even when its spectral law P is
not product, there is also an exact nonperfect characterization:
the optimal guessing probability is the maximum **squared classical
fidelity** between P and the uniform-marginal polytope defined below.

## Geometry of perfect discrimination

Put k=n−t, p_i=(1+c_i)/2 and let P be the product probability on
basis strings with probability p_i of zero. For each k-subset C of
survivors let U_C be the probability laws on all n coordinates whose
marginal on C is uniform. Let U be the convex hull of their union.
This is a finite compact convex polytope (equivalently, distributions
splittable into nonnegative pieces having uniform survivor marginals).
The [exact sequential reduction](../pq-sequential-pure-disclosure/SEQUENTIAL.md)
shows that perfect guessing is equivalent to P∈U. Since each law
in U_C has atom masses at most 2^(−k), P∈U requires
∏p_i = max_z P(z) ≤ 2^(−k). We prove sufficiency.

For a real test function f on binary strings, the support value of
U_C is

```text
Φ_C(f) = 2^(−k) Σ_{z_C} max_{z_[n]∖C} f(z).
```

An optimizer chooses one maximizing hidden configuration for each
survivor label. Finite-dimensional convex separation says P∈U
exactly when E_P f≤max_C Φ_C(f) for every f.

### Compression reduces the dual to decreasing tests

In coordinate i, sort each pair f(0,r),f(1,r), sending the larger
value to bit zero. Since p_i≥1/2 and P is product, this does not
decrease E_P f. It does not increase any Φ_C:
* If i∉C, taking the maximum over that coordinate commutes with
  pairwise sorting.
* If i∈C, fix a pattern on C∖{i}; let A and B be the maxima in
  the two columns before sorting. The new maximum in the high
  column is max(A,B), and the new maximum in the low column
  is at most min(A,B). Hence the sum cannot increase.

The operation preserves monotonicity in previously sorted coordinates
because both maximum and minimum are monotone in their two arguments.
After sorting all coordinates, it suffices to prove the inequality
for coordinatewise decreasing f. For such f, Φ_C(f)=E f(Y_C)
where Y_C has independent fair bits on C and zeros elsewhere.

### Product rounding proves the dual inequality

If ∏p_i<2^(−k), increase some p_i, within [1/2,1], until equality.
This only increases the expectation of any decreasing f, so it
suffices to handle the equality case. This can be done one coordinate
at a time, stopping in the first coordinate that reaches the desired
product. For equality and two interior probabilities a,b∈(1/2,1),
write A=ab. The interval

```text
[ℓ,h] = [max(1/2,A), min(1,2A)]
```

contains a in its interior and consists precisely of a' for which
a', b'=A/a' are both in [1/2,1]. Randomly round a' to ℓ or h
with probabilities that give E a'=a. In each branch a'b'=A
exactly, at least one of the two coordinates is now an endpoint,
and E b'=A E(1/a')≥A/a=b by convexity of reciprocal.

For the pair of binary bits, probability of 00 is unchanged.
The two 00-plus-one-singleton downsets' probabilities are the
respective zero probabilities, so they do not decrease.
The downset excluding 11 has probability a+b−ab, so its
probability also does not decrease. These are all nontrivial
downsets in the binary square. Consequently every decreasing
function on the two bits has no smaller expectation under the
mixture of rounded pair laws (use its downset level sets).
Condition on all other coordinates, which are unchanged, to lift
this to every decreasing test on the cube.

Repeat on each branch whenever at least two coordinates are
interior. At each step at least one becomes an endpoint. A lone
interior coordinate at the end is impossible: multiplying all
the endpoint probabilities gives a power of two, and an interior
probability cannot supply the integer power needed for 2^(−k).
Thus terminal product laws have exactly k fair coordinates
and the others deterministic zero. By the proved expectation
comparison, E_P f is bounded by their mixture's expectation
and hence by max_C E f(Y_C)=max_C Φ_C(f).
The dual criterion proves P∈U. This establishes the exact condition
∏(1+c_i)≤2^t without exchangeability or a bin-packing restriction.

## Nonperfect optimum as fidelity to the same polytope

Here P can be an arbitrary spectral law of a uniform pure binary
phase ensemble. For a nonnegative split w_C of P, let q_C be its
survivor marginal, and let L=2^k. The sequential theorem gives
the common optimum of batch and sequential disclosures as the
maximum of Σ_C (Σ_a √q_C(a))²/L.

Take a split v_C of a law Q∈U whose survivor marginals are
λ_C/L, where λ_C are nonnegative and sum to one. For fixed w,
the maximum joint split affinity is

```text
max_v Σ_{C,z} √(w_C(z)v_C(z))
  = max_λ Σ_C √λ_C · L^(−1/2) Σ_a √q_C(a)
  = √[Σ_C (Σ_a √q_C(a))²/L].
```

The first equality is Cauchy within each survivor fiber, attained
by making v_C proportional to w_C there (if a fiber has zero
w mass any allocation is equally good). The second is Cauchy
on the vector of branch affinities, with λ chosen proportional
to their squares.

Alternatively for each fixed Q and its split v, Cauchy when
combining C-labels gives a joint affinity at most Σ_z √(P(z)Q(z)).
This is attained by choosing w_C(z)=P(z)v_C(z)/Q(z) on Q(z)>0
and any valid split where Q(z)=0. Thus optimizing in the opposite
order gives exactly the same optimum. Squaring it proves

```text
G = max_{Q∈U} (Σ_z √(P(z)Q(z)))².
```

This is not a claim that the largest atom alone determines the
degree of error. Only perfect success admits the simple product
cutoff proved above for arbitrary heterogeneous overlaps.

## Verification and scope

The arithmetic replay checks genuinely heterogeneous rational
boundary instances, reciprocal rounding and the column-max
compression, rather than performing an approximate convex fit.
Lean verifies the local pairwise inequalities, not the full
convex separation or operational quantum reduction. The two
theorems above are written proofs with independent review.
Related [non-oblivious bit-fixing law terminology](https://drops.dagstuhl.de/storage/00lipics/lipics-vol353-approx-random2025/html/LIPIcs.APPROX-RANDOM.2025.33/LIPIcs.APPROX-RANDOM.2025.33.html)
describes the survivor-marginal polytope; the cited use is structural
terminology, not a priority claim. Direct Google results were unavailable.
