# Every order-79 bipartite same-side three-port arm has C4, C8, or C16

Let G be a finite simple bipartite graph on 79 vertices with exactly
three degree-two vertices, all on one side, and every other vertex of
degree three. Then G has a cycle of length 4, 8, or 16. This is a
scoped computer-assisted finite theorem, **not** an end-to-end Lean
proof or a resolution of Erdős–Gyárfás.

## No clean hexagon

A clean hexagon avoids ports and their neighbors. In its absence, assume
no C4, C8 or C16. Degree balance gives (40,39) sides. Keep 33 vertices
on the second side avoiding all at most six port neighbors and all 37
nonport vertices on the first side. All 99 incidences from the kept
second side remain. Strip isolated vertices and leaves: the edge excess
is at least 29, orders satisfy p≤37 and q≤33, the second-side degree
defect is at most six, and the core has girth at least ten and no C16.

The [original census and necessary inequalities](../eg79-no-clean-baseline/BASELINE.md)
reduce nonpure possibilities to three cores. The [uniform guard filter](../eg79-nonpure-uniform-guards/UNIFORM-README.md)
excludes (34,33,96), the [two-defect replay](../erdos-gyarfas/order79-two-d-complete/README.md)
excludes (35,33,97), and the [one-defect replay](../erdos-gyarfas/order79-one-d-complete/README.md)
excludes (36,33,98). These count patterns, not candidate full graphs.

The [smaller pure core proof](../eg79-no-clean-pure-scout/PURE79-LOW.md)
and [p=36 replay](../eg79-no-clean-pure-scout/PURE79-P36.md) leave the
pure (37,33,99) remainder. Its exact 270-profile ledger partitions into 32
earlier [type-two-free](../erdos-gyarfas/order79-type-two-free/) and [one-type-two](https://github.com/derekblair/math-proofs/commit/b059b149057e35a3bcc621aedc45c66318482f2f) closures, [74 low-strong exclusions](../erdos-gyarfas/order79-pure-lowstrong-multiple-path/README.md),
[79 additional strong-equality and 66 additional medium-capacity exclusions](../erdos-gyarfas/order79-pure-capacity39/README.md),
and [19 final profiles](../erdos-gyarfas/order79-pure-last19/README.md).
The final packet pins the predecessor ledger and verifies that the
remaining labeled partial placements all fail the necessary cubic type-one
completion. This exhausts the no-clean branch.

## Clean hexagon

Use the [proved order-75 shell geometry](../eg75-three-port-complete/ORDER75-COMPLETE.md)
and the [order-77 deterministic shell enumeration](../eg77-three-port-complete/ORDER77-COMPLETE.md).
At order 79 the no-ear suffix sides have 28/27 vertices and the one-ear
sides 29/28. The exterior pools each gain one interchangeable vertex;
already at least three slots were available where all three marked
ports needed them. The C++ port orbit census is checked independently
by the Python group/orbit computations. The no-ear roster includes
each count (including tiers 0 through 3) exactly once before subdivision.

The two exact path predicates use identical shell generation and suffix
traversal but check if an insertion creates C4, C8 or C16 in different
ways (literal exact-length paths versus meet-in-the-middle where enabled).
All accepted receipts agree; there are no witnesses or stopped runs.
The count in each row is for one predicate, not a sum over both. Nodes
and queries can include repeated traversal above a shard cut.

| Shell | Canonical shards | Port seeds | Nodes | Path queries | Transfers |
|---|---:|---:|---:|---:|---:|
| No ear | 504 | 4,397 | 247,601,737 | 12,608,634,776 | 8,100,244 |
| One ear | 558 | 558 | 77,166,124 | 3,152,674,858 | 2,019,271 |

A transfer is allowed if the saturated clean ring persists and its
potential count of ports at ring distance two is strictly below the
current tier. It can land in a different shell type. Possible future
incidence uses a fixed remaining source/destination pair, available
degree, and a monotone necessary forbidden-path filter. Already present
ring and spoke incidences persist in a completion. Induct on port tier
starting at zero; no positive-tier transfer can be circular.

Within tier zero, directly sealed foundations consist of 130 one-ear
and 98 positive adjacent-branch-grandchild-collision no-ear shards.
Each is uncapped, witness-free, and transfer-free for both predicates.
The only additional rank-zero search, no-ear ordinal 8 of the zero
collision mode, may transfer only into one of those foundations. A
new saturated clean hexagon with no possible distance-two port and
an existing spoke ear or adjacent-branch grandchild edge remains in
that foundation in every completion; neither fact uses a future
unforced edge. Independent orbit counts give the nine zero-collision,
zero-tier ordered port orbits, and the accepted receipts cover all.

Ordinal 8 has exactly 155 prefixes at the third bidirectional
neighborhood choice. The accepted residues 0–8 modulo 16 and the
singleton prefixes for the remaining residue classes form an exact
disjoint partition. Each prefix before this cut is examined by every
run, and any solution closing before the cut would have been recorded.
The two predicates exactly match each selected terminal result.
No capped alternatives or depth-five backup receipts contribute to
the accepted proof. The positive tier uses 27 per-seed subgroups
where needed, with exact coverage of every ordinal in each grouped
range and matched predicates throughout.

## Consequence for the same Halin shore

The [order-77 result](../eg77-three-port-complete/ORDER77-COMPLETE.md)
forced each nonsingleton arm of the specified 15-vertex Halin-shore
configuration (two-vertex separator, three same-side bipartite
three-port arms) to have at least 79 vertices. The bipartite degree
balance makes each arm odd-order. The order-79 exclusion therefore
forces at least 81 per arm, raising this configuration's bound from
254 to **15 + 2 + 3×81 = 260**. This is not a lower bound for arbitrary
counterexamples or a claim about a different separator configuration.

## Replay

Clean-source archive SHA-256:
`d1c5f1d1cea7c9de9a2467eba3d30ef4f23571d9e7b091d29208cf2bcbaf67ee`.
In a new directory extract it and run:

```sh
sha256sum -c SOURCE.sha256
python3 orbit79-burnside.py | cmp - BURNSIDE79.log
python3 port-orbits79.py | cmp - ORBITS79.log
{ python3 audit79-combined.py all; python3 audit79-combined.py ear; } | cmp - TERMINAL.log
cp TERMINAL-JOBS.jsonl check-selection.jsonl
python3 select79-terminal.py
cmp TERMINAL-JOBS.jsonl check-selection.jsonl
python3 replay79-terminal.py --build --smoke --jobs 4
```

A fresh extraction matched all 2,626 checksums, both orbit transcripts
and all 2,604 selected search receipts. A cold compile and eight
representative raw solver reruns also matched. To rebuild all selected
raw results instead of the eight smoke tests, omit `--smoke`;
the full replay can be substantially slower. The two original complete
runs over the selected inputs are already represented in the paired
terminal transcripts. This archive covers the clean case; the linked
no-clean proof packets are also required.
