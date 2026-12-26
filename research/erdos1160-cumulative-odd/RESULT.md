# Explicit windows for cumulative odd group counts

For a finite group order n let g(n) count isomorphism classes. This packet compares the
sum of g(n) over positive odd n≤2^m to g(2^m), a stronger target than the individual
odd-order result and a restriction of Blackburn–Neumann–Venkataraman Question 22.18.
The comparison holds for every integer m≥0, with equality only at m=0,1,2.

It is not the cumulative comparison over even and odd orders, and it is not an
end-to-end Lean theorem. The low table includes n=1; inclusive and strict cutoffs are
equivalent for m≥1 since 2^m is then even.

## Table range and geometric grouping

For m≤13, the checks use every relevant entry of the independently pinned
[TUBS group-number table](https://raw.githubusercontent.com/olexandr-konovalov/gnu/9d360aceb949830c431277cd2d47ee01e5ef6df9/data/gnu50000.txt).
The proof of the [individual odd-order case](../erdos1160-odd-all/erdos1160-odd-all-proof.md)
gives the exact small powers of two, corrected 1024 count and Higman lower exponent E(m).
Equality for the inclusive odd sum occurs at m=0,1,2; all tested m≥3 are strict.

For every m=14,…,236, use every geometric and literal order bound from the
individual odd-order proof, but with threshold L=E(m)−m−1 instead of E(m).
For all covered odd orders whose upper log bound is ≤L, charge at most a quarter
of 2^E in total: there are at most 2^(m−1) positive odd orders. This charge also already
covers g(1)=1 and all pure prime powers that meet L; neither must be double-counted.
For each residual concrete order, the replay takes the minimum exact rational upper
log bound from the available analytic models (or the two preserved literal exceptions)
and rounds upwards. A deduplicated order with integer exponent bound U contributes
at most 2^(U−E). The script asserts that the reserve quarter plus the resulting exact
dyadic sum is <1, and aborts if any unresolved large cofactor interval remains.
A block pruned at the new lower threshold requires no exact count from a table.

## Stronger prime-power comparison for the cumulative reserve

For a fixed odd p and a rank-d p-group, descend through central C_p subgroups inside
the Frattini subgroup until reaching the elementary abelian base C_p^d. For the first
reverse step, commutators give an alternating form on the base vector space with
values in C_p. The p-th power of a lift gives a linear functional there, because
the class-two correction exponent p(p−1)/2 is divisible by p and the central kernel
has exponent p. These two maps determine the extension up to the chosen bases:
the lifted generator powers and commutators give a presentation whose ordered
relative normal forms have at most p^(d+1) representatives, and any realized datum
reduces to that presentation.

For alternating rank 2r, put the form in symplectic-plus-radical coordinates.
If the functional is nonzero on the radical, basis change in the radical and a
shear from the symplectic space to that radical normalize it to a single radical
coordinate. Otherwise it reduces to zero or one nonzero symplectic covector,
since the symplectic group is transitive on nonzero vectors and hence covectors.
Thus at most 3(floor(d/2)+1) first-step isomorphism types suffice. The remaining
steps use the normalized nonzero relator-vector orbit counts from the
[prime-power comparison](../erdos1160-odd-prime-powers/erdos1160-odd-prime-powers-proof.md),
with no use of unreported group numbers. The cyclic rank-one type and the no-step
elementary abelian type are included, and the cases of prime order or its square are
immediate.

The exact finite replay shows the L comparison for prime powers at m=14,…,20.
For all m≥21 the pure cubic lower margin over the pure-prime-power upper exponent
is at least m(4117m²−75264m−56448)/169344. Subtracting m+1 leaves a polynomial in
m−21 with strictly positive coefficients, checked exactly by the boundary replay.

## Uniform large-m tail

The [repaired prescribed-Sylow bound with coefficient 98](../erdos1160-effective-odd-60/erdos1160-bnv-98-repair.md)
and Feit–Thompson give a bound on log₂ g(n) for each odd n≤2^m. Put
ρ=84/53<log₂3. For a fixed Sylow roster the cubic term is at most m³/(8ρ²)
by the sum-of-cubes inequality. The remaining terms, including the choices of
Sylow types, give a full upper exponent
m³/(8ρ²)+8m²/ρ+(98/ρ+1/3)m.
Higman's lower exponent Q(m)=2m³/27−4m²/9 exceeds it by more than m when m≥237:
the difference divided by m at 237 is 33205/18816>1, and its derivative is
positive and increasing thereafter. Multiplying the individual bounds by the
number of positive odd orders (≤2^(m−1)) still gives a strict inequality.
These are explicit cumulative odd-only windows, not a claim about the full sum.

## Replay summary

Across the middle 223 exponents, the replays recorded 1,731 ordinary blocks,
12,642,092 ordinary cofactor entries, 260 recursively tested large blocks
and 9 individually charged order occurrences. The largest normalized
reserve-plus-residual bound is exactly 209/256, at m=15. Run `bash replay.sh`
with Python 3, or supply the pinned table already downloaded using
`GNU_TABLE=/path/to/gnu50000.txt bash replay.sh`.
