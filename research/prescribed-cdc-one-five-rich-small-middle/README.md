# Two-edge path: a rich (1,5) end, small opposite end and small middle twig

Assume the six-mark common core is exactly two edges in a path.
The left endpoint arms have disjoint supports (1,5), with its
singleton x; the other endpoint partition is (2,4) or (3,3).
The middle twig uses one or two marks. This certificate handles
rich five-mark endpoint arms in the terminal classes replayed
below, with no height or order bound. Thin cases are settled in
the companion small-middle packet. The ordinary robust-five
flow theorem and exact first-rich-birth and thin profile
catalogue are imported.

Reroot at the stem of the left five-mark arm. The entire other
side is a physical environment: a fork of the two opposite
endpoint arms, grafted once along the true path to the middle
arm, then grafted once to singleton x. These exact profiles
and paired cut caps are constructed at the relevant actual
orientations. Any load of the environment at x≠0 cannot balance
the left five-arm. Every normalized five-mark profile in a
no-flow graph must therefore be contained in the complement T
of the environment's exact x=0 fiber. The root demands are
computed from the two E cap pairs of each five-mark subset at
x=0/1, so every one of the 31 physical cut constraints still
applies. For a prospective cap pair (q,r) of the five-arm,
the requirement is q ≥ 4-min(a,c), r ≥ 4-min(b,d) for fixed
E upper pairs (a,b), (c,d) at the two placements of x. Pareto
unions only enlarge the possible demands. The singleton x cut
is handled separately when the visible subset is empty.
Lean checks the compound demand identities.

The actual profile must be completely inside T while meeting
these demands, whether or not any upper cap witness is
attainable for another mask. The inverse terminal uses the
established rich backward procedure: a rich profile contains
a complete H or V on the local five labels. A fork with two
rich children is FULL, by the elementary independent axis
palette argument. FULL and pure Klein pair periods in any
original arm already lift a smaller robust flow, so a rich
lineage is either a first birth or consists of exactly one
rich carried child and a thin sibling. A further rich ancestor
has an H line, so inverse transitions need not start from
V-only targets. Each possible thin sibling has a verified
color subset with the appropriate upper cut pair envelope.
For every sibling point the recoded carried profile must be
inside its corresponding translation of T; intersect these
requirements. Couple them to the exact inverse cut demand
under the sibling's upper cut values. This is safe even though
cohort colors and cap upper witnesses are not jointly literal.

The reverse graph is finite and quotient by mark permutations.
Propagate per-mask Pareto demands to a fixed point, then test
all exact first-rich-birth rows and their full relabeling orbits
for both complete profile containment and all propagated cap
requirements. This scans a conservative model; zero survivors
proves no real origin. Lean separately checks the elementary
pullback and clipped inverse inequalities in ReverseCut.lean.
The backward source is reused from the earlier one+five
single-edge terminal proof, with only include paths adapted.

Replay: LE=/path/to/lean ./replay.sh [four-cap-table]
[exact-ordinary-five-profile-file OR pinned vertical packet].
Without data arguments, read the adjacent four-mark shards
and regenerate the ordinary-five source tables with their
known fast.cpp and export.cpp; exact input hashes are required.
The main terminal search is exact external C++, not an
end-to-end Lean theorem.

All four classes have no rich survivor, with the counts
below. The final column counts first births that fit the
color target, none meet every propagated cut requirement.

| Opposite split | Middle support | Literal targets | Reverse states | Birth checks | Color-compatible |
|---|---:|---:|---:|---:|---:|
| (3,3) | 1 | 1343 | 530 | 528662466 | 3857 |
| (3,3) | 2 | 5371 | 606 | 542788297 | 2962 |
| (2,4) | 1 | 10419 | 1414 | 1353603202 | 3518 |
| (2,4) | 2 | 46762 | 1719 | 1382030541 | 5431 |

Together with the earlier thin packet this settles all (1,5)
ends against (2,4) or (3,3) ends for a one- or two-mark
middle twig. If CASE=2-2 (or another row), replay only that
row after checking exact common inputs; the default is all four.
