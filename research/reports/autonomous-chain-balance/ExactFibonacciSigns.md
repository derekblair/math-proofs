# Exact balance signs in Fibonacci-run posets

**Scope:** an effective exact decision procedure for any *fixed* finite template with arbitrarily long Fibonacci runs, including equality and all possible balancing pairs. Also an explicit 5-thin family whose designated pair flips across 2/3 at the smallest possible nonzero distance for its extension counts. The general 1/3–2/3 conjecture is not resolved, and the oscillating family is not a counterexample.

## 1. Exact two-port transfer

A block is a finite nonempty poset with a specified minimal input port and maximal output port, distinct when both are used. Take an ordinal sum of a sequence of fixed blocks together with slots containing a variable number of identical Fibonacci blocks F. At each actual block boundary omit just the comparison between its left output port and right input port. The resulting relation remains transitive: the left mark is maximal, the right mark minimal, and no intermediate block lies between adjacent blocks that would imply the omitted comparison. All other cross-block pairs are comparable.

Fix an extension in each block. A cross-boundary inversion can occur only for the omitted pair; this requires it to be the last and first members of its blocks. Conversely in that case the two consecutive marks in the canonical concatenation can optionally be swapped. At adjacent boundaries the endpoint positions cannot coincide because a block's marks are distinct. Thus, conditional on internal orders, the options are independent and give a product of factors 1+out_i·in_(i+1), each flag in {0,1}. Conversely every extension arises uniquely from the block orders and those options: abstract cross-block inversions are only at the omitted pairs. For an internal comparison, restrict the local extension counts to that event; for the sole incomparable pair straddling a boundary, the inversion is counted by replacing 1+out·in with out·in there. In both cases the ratio counts exactly the desired event.

Take F to be a chain a<b plus an isolated point c, with ports a,b. Its local flag matrix (rows first=a, columns last=b, indexed 0,1) is D=[[0,1],[1,1]]; the boundary factor matrix is W=[[1,1],[1,2]]. Thus the repeat transfer can be taken as T=D W=[[1,2],[2,3]]. Its eigenvalues are λ=2+√5>0 and μ=2−√5<0. A one-sided message x transforms by f(x)=(2+x)/(3+2x), whose positive fixed point is α=(√5−1)/2. This is a block encoding of the classical Fibonacci near-extremal mechanism; the finite-template result below concerns exact signs rather than the classical limiting bound.

## 2. Eliminating the infinite list of comparisons

Only within-block pairs and the omitted boundary pairs need checking. In the interior of a Fibonacci run, a block F has an F neighbor on each side. Its left and right messages x,y are in [3/5,2/3] because f maps [0,1] to that interval. Its three extension weights are 1+x, (1+x)(1+y), 1+y. The two candidate minority probabilities are (1+y)/Z and (1+x)/Z with Z=3+2x+2y+xy. Both are strictly less than 1/3: for example y < 2x+xy is immediate in this box. Every F–F boundary itself has minority probability at most (4/9)/(1+4/9)=4/13. This uses the outgoing messages derived by applying f on the two sides of that boundary, irrespective of anything farther away.

Consequently a balancing pair can only occur in a fixed block, in one of the two endpoint Fibonacci blocks of a run, or at a boundary touching a fixed non-Fibonacci block. Split each parameter into length 0, length 1, and length at least 2; in the last branch retain first and last blocks as named fixed pieces and shift the variable exponent by 2. This gives finitely many candidate comparisons and a constant finite transfer product per candidate containing powers T^m_j. Counting extensions supplies a strictly positive denominator. Test the two inclusive thresholds by taking signs of 3N−Z and 3N−2Z, where N is the event count and Z total. Comparable pairs cannot witness, and the trivial all-chain pattern can be detected separately.

## 3. Effective semilinearity, including equality

After multiplying out each fixed transfer product with T^m=λ^m P₊+μ^m P₋, divide by the positive λ powers. One obtains a finite exponential sum

    H(m) = sum_i a_i ρ^(L_i(m)),   ρ = μ/λ < 0,   |ρ| < 1,

with real algebraic coefficients a_i, and integer affine forms L_i (in these applications sums of distinct run lengths, with fixed offsets absorbed into the coefficients). The sign regions H<0, H=0, H>0 are effectively Presburger-definable. Here is a constructive sign elimination proof.

Split by parities of all integer coordinates, absorb the resulting signs in the coefficients, and set q=|ρ|. Partition by a fixed weak/lexicographic order of the exponent forms (ties can use the underlying index). For the smallest surviving exponent e with nonzero coefficient A, divide through by q^e. If all terms have been removed the sign is zero. If only one remains use its coefficient sign. Otherwise let d be the gap to the second-smallest exponent with coefficient B and let R be the sum of absolute coefficients other than A. Choose an integer T≥1 with R q^T<|A|, by exact algebraic comparisons; it exists. On d≥T the sign is sign(A), since all larger exponent contributions are dominated. On d<T split into the finitely many integers d=0,…,T−1; merge the two leading terms, replacing A by A+B q^d at exponent e, deleting both if it is exactly zero. Recurse. Each recursive branch decreases term count, and the branch guards are linear equalities/inequalities or parity conditions. Every decision, including exact coefficient cancellation, is over real algebraic numbers. This is a finite union of Presburger cells.

Therefore, **for every fixed template the set of run-length tuples giving a nonchain without a 1/3-balanced pair is an effectively computable semilinear set.** It is decidable whether any length choice in that template gives a counterexample, and a tuple can be extracted if it exists. This is exact rather than a positive-gap approximation. It does not decide the conjecture over *all* templates or the already generalized finite-degree word class; the number and content of fixed cores here are fixed inputs, with only repeated Fibonacci run lengths unbounded. No unrestricted pumping theorem is assumed.

## 4. Six-element example: exact oscillation at the integer granularity

Use six canonically labeled elements 0,…,5 with predecessor masks [0,0,0,1,2,15] and input/output ports 1 and 4. Attach m Fibonacci blocks on the left and n on the right; permit either length to be zero. The available comparison is 3 preceding 4. Core extension counts in coefficient order (constant,x,y,xy) are

    total Z(x,y) = 42 + 15x + 12y + 3xy
    event N(x,y) = 27 +  7x + 12y + 3xy.

Here x=f^m(0), y=f^n(0). The lower inequality always holds because 3N−Z=39+6x+24y+6xy. For the upper inequality set E=(3N−2Z)/3=−1−3x+4y+xy. Use α²+α−1=0 to rewrite

    E = (4+x)(y−α) + (α−3)(x−α).

Exact contraction gives f(x)−α=−(x−α)/[(3+2x)(3+2α)], so the deviations alternate in sign (positive for odd length), and the longer-tail deviation has magnitude less than one ninth of the shorter one when lengths differ. Since 0≤x≤1 and 0<α<1, the shorter deviation dominates the formula: for m<n its coefficient has negative sign; for m>n the right coefficient is positive. For equal lengths, E=x²+x−1 and has sign x−α. Thus the pair is balanced exactly when **(m<n and m odd) or (m≥n and n even)**.

In particular on equal lengths write x=a_m/b_m, with (a₀,b₀)=(0,1), and (a_{m+1},b_{m+1})=(a_m+2b_m,2a_m+3b_m). These integers are the outgoing mark and total extension counts of the tail (not just reduced fractions). The integer defect a²+ab−b² flips sign and starts at −1. If Z_m denotes the literal total count of the full equal-tail poset, then

    Z_m = 42 b_m² + 27 a_m b_m + 3 a_m²,
    Pr[3 precedes 4] − 2/3 = (−1)^(m+1) / Z_m.

So the exact margin is one integer extension count at exponentially large Z_m. The maximum incomparability degree is five. Any fixed-radius canonical-band window around the core (or fixed-radius neighborhood in the incomparability graph) is identical once both tails are long, yet the designated comparison alternates in or out of balance. This rules out using an unqualified bounded-radius sign test for an individual comparison even within a bounded-degree family. It does not rule out a local rule that finds *some* pair: in this very example, pair (0,1) is balanced across all messages x,y in [0,1]. Indeed both threshold differences are bilinear and satisfy their signs at all four corners (event/total 23/42, 31/54, 23/57, 31/72).

## Checks and literature

- Naturally labeled central posets through order 7, distinct legal marked ports: independent exact census includes 4,824 order-6 posets with 84 oscillating threshold equalities, and 96,428 order-7 posets with 1,378 such marked equalities. The count is of oriented-pair/threshold/mark instances, not unlabeled isomorphism classes.
- Literal whole-poset verification against the algebraic transfer: 9 glued templates (17,028 actual extensions); exact 2,401 sign checks and 128 equal-tail oscillations. Separate Z[√5] replay compared 8,192 exact signed sums against the leading-term/close-gap merge algorithm, with 624 merges and 147 exact cancellations of leading pairs.
- Lean 4.36.0 checks finite core counts, the signed quadratic-invariant recurrence, and the scaled comparison identity with standard axioms only (propext/Classical.choice/Quot.sound as reported); the gluing and semilinearity proofs are written, not fully formalized.
- Dec 3 primary papers checked: [Brightwell–Felsner–Trotter](https://trotter.math.gatech.edu/papers/97.pdf), [Aires–Chan–Pak–Panova v2](https://arxiv.org/html/2609.30888v2), the [Chan–Pak survey](https://doi.org/10.4171/EMSS/97), and the existing [one-sided transfer draft](https://github.com/derekblair/math-proofs/pull/262). Search terms included two-sided Fibonacci poset transfer and common-base exponential signs. Actual Google could not be verified (browser initialization quota). No priority or full conjecture claim.
