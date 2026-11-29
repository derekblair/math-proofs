# Sharp three-term asymptotics of cubic moments for fixed-rank stars

Let F be a finite nonempty intersection-closed family of M distinct sets. Choose any
collection of distinct fixed-rank members, and let S_i be their containing
stars. Assume |S_i ∩ S_j|≤1 for i≠j and |S_i|≤αM. Then

    Σ_i (|S_i|/M)^3 ≤ α/4 + 2α²                     (0 ≤ α ≤ 1/8),
    Σ_i (|S_i|/M)^3 ≤ α/4 + (3/2)α² + 28α³        (0 ≤ α ≤ 1/16).

The first three coefficients 1/4, 3/2, and −4 are sharp in the upper-envelope
sense as α tends to zero. The claim is about this cubic incidence statistic, not
about all rank-star intersection systems or a solution to Frankl.

## Private points and two moment bounds

The base member of each selected star belongs to no other selected star,
since distinct members at the same rank are incomparable. Remove these m
private members from the M-point universe; the remaining star sizes are
g_i−1. Put x=m/M, b=1/M, A=α−b, a_i=(g_i−1)/M, and P_j=Σ_i a_i^j.
Empty collections and zero-padded terminal cases follow directly; if the
collection is nonempty then A≥0. The original moment P satisfies exactly

    P = P_3 + 3b P_2 + 3b² P_1 + x b².

On the M−m remaining points let f(t) be the sum of a_i² for stars containing
t. Weighted Cauchy–Schwarz and pairwise overlap at most one give

    P_3²/(1−x) ≤ Σ_i a_i^5 + b P_2² − b Σ_i a_i^4
              ≤ (A²−Ab) P_3 + b P_2².

Indeed the sum of f(t) is M P_3, and the square expansion has overlap
off-diagonal at most one. Nonzero a_i are at least b, so
a_i²−b a_i≤A²−Ab on contributing terms. In case P_3=0, the inequality
below holds without division (if A<b then no a_i is nonzero).
Also P_2²≤m Σ_i a_i^4≤m A P_3, by another Cauchy–Schwarz. Hence

    P_3 ≤ (1−x)(xA + A²−Ab).

If all private points exhaust the universe, all nonzero reduced sizes
vanish, and the same final bounds follow directly. If A<b and all
reduced sizes vanish, use the displayed P_3 bound only after replacing
A²−Ab with 0, or check P=xb² directly; for α≤1/8, xb²≤α² suffices.

Counting ordered pairs of remaining points gives
P_2−bP_1≤(1−x)(1−x−b). As P_1≤mA, this implies

    P_2 ≤ min(m A², (1−x)² + xA),
    P_3 ≤ A(1−x)² + xA² − Ab(1−x).

Restoring the private points using 3bP_2≤3xA² yields both
P≤α x(1−x)+(1+2x)α² and P≤α(1−x)²+4xα². On x≤1/2 the first expression
is increasing up to x=1/2; on x≥1/2 the second is convex and bounded by
its endpoint maximum. If α≤1/8 the larger endpoint value is
α/4+2α².

## Explicit sharp second-order bound

A coarse bound retaining A is P≤A/4+3α². Thus b≥6α² already implies
P≤α/4+1.5α². Otherwise assume b≤6α² and write z=x−1/2, so A≥α/2
when α≤1/16. Using the weighted bound on P_3 and the exact reconstruction,

    P ≤ α/4 + α²/2 − b/4 − A z²
          + (−α²+6αb−4b²)z
          + 3 min(xA², b[(1−x)²+xA]).

If b≤2α², take the second entry of the minimum. Its contribution to the
constant, together with −b/4, is b/2+(3/2)bA ≤ α²+3α³. The resulting
coefficient of z² is −α+4b ≤−α/2; the coefficient of z is in
[−7α²,0]. Completing the square costs at most (49/2)α³, so the total
remainder is at most 28α³.

If 2α²≤b≤6α², bound the first entry by xα². The new constant is at
most α/4+1.5α², the quadratic coefficient at most −α/2, and the linear
coefficient is between zero and (17/4)α². Square completion then costs
less than 10α³. This covers every case without assuming x is exactly
one half.

## The sharp cubic correction

For literal intersection-closed families the upper envelope through third
order is also sharp:

    limsup as α→0 of (P−α/4−(3/2)α²)/α³  = −4.

Here the limsup is over admissible finite families with a star-size cap α.
To prove the upper, it suffices to consider arbitrary sequences with
P≥α/4+(3/2)α²−O(α³); any sequence not having a subsequence of this form has
third-order quotient tending to minus infinity. The coarse bound first gives
b≤6α²+O(α³), so the quadratic dominates by α/2 for all sufficiently small α.
The two square-completion proofs above, retaining −(α/4)z² in each, give uniform localization
z=O(α) and b=2α²+O(α³). In detail, the small-b case retains the extra
nonpositive constant −(2α²−b)/2, and the large-b case retains
−(b−2α²)/4. The bounded third-order assumption makes both penalties,
and αz², at most O(α³).

Let Z=z/α and C=(b−2α²)/α³. Both stay bounded. Before accounting for the
bottom family member, the exact upper envelopes obtained by taking
each of the two restoration bounds in turn are

    U_A = α x(1−x) + (1+2x)α² − b x(1−x) − 3αb + (2−x)b²,
    U_B = α x(1−x) + (1−x)α²
          + b[(1−x)(3−4x)+(9x−3)α] − (1+4x)b².

In U_B use the sharper pair estimate P_2≤(1−x)²+xα−b. For the actual
intersection-closed family, the common intersection of all members is
itself a member. It lies in none of the selected stars: selecting it
as a base would give size M, excluded by α<1. Thus remove it along
with the m private bases in the weighted Cauchy step, leaving a factor
1−x−b in place of 1−x. Both envelopes improve by
b(xA+A²−Ab)=α³+O(α⁴). Their resulting cubic coefficients are

    −Z²+2Z−C/4−7       and       −Z²−7Z+C/2+2,

respectively, with uniform O(α⁴) errors on bounded Z,C.

The two parameters cannot be chosen independently. Define utilization
u=P_3/(mA³)≤1. Hölder gives P_2³≤m P_3², so its use in the weighted bound
replaces xA by xA·u^(1/3), even after removing the bottom. On our near-optimal
sequence this extra loss can be at most O(α³), because the uncorrected
U_A is already α/4+(3/2)α²+O(α³). Since
(1−x−b)xA is of order α, it follows that 1−u=O(α²).
Consequently mA³−P_3=O(α³), and likewise mα³−P=O(α³): for each a_i∈[0,A],
the ratio of deficits
[α³−(a_i+b)³]/[A³−a_i³] is at most 3(α/A)² when the denominator is nonzero.
Now
    mα³ = xα³/b = α/4+(Z/2−C/8)α²+O(α³).
Comparison with P=α/4+(3/2)α²+O(α³) forces C=4Z−12+O(α).
Substitution gives cubic upper coefficients −Z²+Z−4 and −Z²−5Z−4.
Their minimum is at most −4, taking the first for Z≤0 and the second
for Z≥0. The construction below attains the bound in the limit.

## Sharp construction

For a projective plane of prime order q, put m=q²+q+1. Take the ground
labels to be its lines. The family consists of the empty set, all m
singletons, and the m bundles of lines through a point. Distinct bundles
intersect in the unique singleton corresponding to the line joining
their points, so the family is intersection closed and M=2m+1. Use the
rank-one singleton members as star bases. Every star has q+2 members,
and two stars meet in exactly one point bundle. With α=(q+2)/M,
its moment is P=mα³ and

    (P−α/4)/α² =
      (12q³+20q²+20q+7)/(8q³+24q²+28q+24) → 3/2.

Its third-order quotient is exactly −(16q²+22q+29)/(4(q+2)²), which tends to
−4. This proves sharpness along prime orders. The accompanying script checks
literal intersection-closed families over six prime fields and the
exact rational formulas, plus 300 abstract linear incidence control families. The Lean supplement checks the scalar
reconstruction and square-completion bounds; the incidence and
projective construction proofs are written, not wholly formalized.
No priority claim.
