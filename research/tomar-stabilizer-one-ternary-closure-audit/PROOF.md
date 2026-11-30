# Independent audit of ternary affine closure

For a fixed pencil sign and chart the original normal form has 45 variables,
38 equality rows and 60 nonzero linear forms. The two gauge rows are
b_(0,1)=1 and u_(01,0)=0. The adapter checks both whole rows, checks every
other equality (and all nonzero forms) is homogeneous, and checks
b_(0,1) itself is among the required nonzero forms. The shared signs enter
the coefficient matrix, not the variable vector. Dropping only b=1
therefore makes a homogeneous system; coordinatewise negation preserves
all equalities and nonzero forms and swaps the two b values without fixed
points. Every orbit contributes exactly one normalized solution. Halving
is exact and the program checks even cardinality.

Changing any required form by an equality row does not change its value
on the equality kernel. Nor does scaling a required form by a unit change
its nonzero predicate. In F3, two nonzeros are equal or negatives. If
A,B,A+B all must be nonzero, A-B must be zero; for A,B,A-B the opposite
holds. If all four are required no solution exists. These implications
apply even when the chosen projective representative of a sum or
difference is its negative. Bulk insertion is safe: rows in one sweep
are reduced against the previous equality space, and every added equality
is necessary on its feasible set. Subsequent rows can only shrink the
equality kernel, without changing the feasible set. Termination follows
because a nontrivial sweep increases equality rank, bounded by 45.
Required forms reduced to zero reject. Absence of a propagation reject
is not a certificate of satisfiability, as the explicit synthetic cap
control shows.

For the final equality kernel V, the reduced required forms are
functionals on V. Choose a basis of their span, of rank k. The map
V -> F3^k evaluating them is surjective by independence and every fibre
has size 3^(dim V-k). Every coordinate is required to be a nonzero sign.
Each dependent form lies entirely in one component of the hypergraph
of supports in these coordinates; choices across disjoint components
are therefore independent. Exhaust every remaining nonzero-coordinate
assignment, testing each completed dependent form. Multiply the
component counts by 3^(dim V-k) and halve. This is an exact finite count,
not just propagation. The Number counter in one component is bounded
by 2^45 below the exact-integer limit, whereas products use BigInt.

Local F3 sum, difference, four-form impossibility, negation preservation
and gauge-swap facts were proved with the ordinary Lean kernel in
TernaryClosure.lean. This is not a full formalization of projective
geometry, encoding or optimized bit arithmetic. Independently inspect
that packed positive/negative masks are disjoint: modulo 3 the positive
result is precisely (+,0), (0,+), (-,-), and the negative result precisely
(-,0), (0,-), (+,+). Thus the mask addition agrees coordinate by
coordinate and sign negation swaps masks. Dictionary keys are injective
for width 45, observing that only homogeneous rows enter them.

The optional adapter uses the exact count to skip the primary emitter
only on sign cases with count zero. Every other sign still uses the
original emitter in unchanged order and checks its count. Each chart
still runs the independently derived exact literal Latin-table count on
all signs, including those skipped. Projected and stationary geometry
checks are unchanged. The original controller is not altered.

The original default Dreamer control compares 136 genuine charts,
1,088 cases, and four selected exact solution sets against the old
dense emitter, plus an abstract exhaustive cap. Its optional wide mode
does not cross-check every case with the dense baseline, so it is not
an independent exact agreement result. The two production-sized
comparisons in benchmark.sh repeat both protocols sequentially in
the same workspace, while the unrelated complete size-two run remains
unchanged. Whole status bytes are compared and checked against immutable
old receipts as well as within each paired benchmark. Neither timing
result is an estimate for a full stratum.
