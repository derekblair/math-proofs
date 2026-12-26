# Exact bounded-archive routing footprint on a ring

For an (n)-slot cycle in the existing ideal fixed-witness model, when the
entire raw archive can expose at most two arbitrary slots, the unique minimum
witness family consists of all live sets. It has (1+n+inom n2) supports.
The same family minimizes the number of supports intersecting **every**
specified serving-slot set (S), even versus larger families. For nonempty
(S), subtract (n), one, or zero from the family size as (|S|=1,2,ge3),
respectively. Thus every nonnegative sum of these tail-routing charges has
an explicit exact optimum. A higher-budget lower bound is sharp at
(tgelceil n/2ceil+1), forcing the full (n(n-1)+1) count; a simple
three-slot-budget construction still beats standalone on larger rings.

Independent controls: 56 literal weighted set-cover optima, 48,640 true
binary-row-span comparisons, exhaustive cardinality uniqueness on orders
3–5, and an explicit order-40 three-slot-budget cover of 1,551 supports
versus 1,561 standalone. These are analytical fixed-witness results, not
a new KEM, a cryptographic implementation, or a Lean claim. Assumes the
earlier ideal setup, immutable authenticated routes, atomic erasure,
no rollback, and jointly realizable authorized classical releases.
