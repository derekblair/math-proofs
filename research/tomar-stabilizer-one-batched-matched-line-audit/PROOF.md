# Matched-line batched geometry audit

For fixed literal two-zero chart and unordered common line of planes P
and Q, the projected enumeration sees only zero and depth-two point
identities and the singleton color of each singleton occurrence. The
normalized affine emitter changes only the singleton value within its
color. A projected seven-slot row already uses nine zeros; its literal
non-singletons are pairwise disjoint and its singleton demands are
(3,3,2,2) for (P,Q,R,S). The exterior slots themselves avoid the common
line. The six unused non-singleton points have types PR,PS,QR,QS,RS,RS.

A concrete exterior lifts such a row exactly when the occurrences of
each color have distinct singleton names. The two three-occurrence
colors contribute three pairwise comparisons each, and the smaller
colors one each: eight in total. Nothing can collide across different
colors. The unique remaining R/S singleton values belong to the two
internal tangents; each tangent also uses its fixed P- and Q-contact
depth point in that lane and one of the two distinct remaining RS
points. Thus the projected row lifts in exactly two ways, differing by
which of these points goes to the R lane. Conversely any valid pair of
interior tangents completing the seven disjoint exterior blocks has
these missing values, and its projection is one of the enumerated rows.
This is the one-line geometric union of interior possibilities, not
concurrent feasibility in distinct lines.

For a finite batch, form one bitset per (singleton occurrence,value)
pair. A comparison's equality mask is the union of its three
same-value intersections; complement in the actual batch and intersect
the eight needed difference tests to get the row's exterior mask.
Union those masks over incident rows for each exterior slot. For each
interior lane and each missing singleton value, use the two present
values' complementary pair tests. Intersect with the surviving row
mask and union in each of its two possible interior tangents. This
enumerates exactly the used tangent bits and then each interior design
is viable precisely when all of its nine required bits occur. Filtering
interior masks to exterior-supported members is sound because the
exterior gate is already necessary. Exact-cover compatibility is still
needed after both lanes are viable.

The default control compares all exterior support IDs, lifted row
counts, interior support IDs and viability bits to per-exterior
geometry on eight specified literal charts and the finite PG(3,3)
positive fixture in all six lines. It repeats precisely 1,906 exteriors,
320 passing exterior support, ten passing both support gates. Local
Lean checks in BatchLocal.lean establish the three-valued difference
table, missing-value table and uniqueness, not the whole incidence
geometry or complete runtime program.

## Exact paired production benchmark

The audit runner collects normalized exteriors in order, in batches
of up to 128, using the old direct code for a remaining batch smaller
than 32. When batching, it computes projected plan once per chart,
replacing only the first (0,1) old direct exterior gate. The unchanged
independent set-based Algorithm X geometry enumeration is still called
for every treated concrete exterior. Every batch exterior support
value is compared in the original geometry's tangent coordinates
after explicit correspondence with the 63 literal slot IDs. If
exterior-supported, independent geometry verifies every batch
inside-support bit and the original lifted method verifies viability.
Both original exact 81-block pair-cover methods still run on every
reached fallback. All other matched lines use the old code. One-zero
emission and its independent literal counts are unchanged.

The benchmark runs exact old and batched status streams on the same
fixed original first-block manifest [2048,3072), then compares both
whole digests against the archived immutable old receipt. Control
timings inside the Dreamer fixture are only matched-line kernels,
not end-to-end benchmarks. No new closure or broad speed claim.

To replay: generate MASTER.log with node master.js and verify
346d583326f04a29eaaf7c4c50aa10cd19689e25180dc1abe149819af230677f.
Then ./benchmark.sh creates the tapes locally; no raw output tapes or
large manifest are distributed. Use Lean 4.27.0 for BatchLocal.lean.
