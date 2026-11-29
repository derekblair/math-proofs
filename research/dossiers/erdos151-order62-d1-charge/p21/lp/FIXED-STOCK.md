# Exact P21 fixed-stock chart fibers

Continue the [old-unmarked P21 projection](../OLD-PROJECTION.md)
with two units of old known-stock loss, seventeen exact triple
columns and all owners of full ambient degree twelve. Still work
under the assumption of no BASE at a saturated marked old. The
four empty chart fibers in that projection are unchanged.

For every surviving physical two-owner embedding the projector
emits its full adjacency masks, the location (h) of the unique
unmarked old, and the marked old Cp target (t) if there is one.
The other ghosts are distinct labels, three of them. Explicit old
chart automorphisms and ghost permutations map full tuples only;
the unmarked owner and any designated Cp target move with the
tuple. Choosing the least element of each orbit preserves coverage.

Use one nonnegative variable for the multiplicity of each possible
large triple, with upper bound three. All owners have degree twelve,
so subtract the source spoke, chart degree, singleton at marked
owners, and *all* physical two-owner incidences from twelve to get
the required triple incidence stock. Ignore the unmarked old in the
saturated set even if it has four known lone incidences. For a
saturated marked old, an independent triple of saturated olds is
prohibited and the remaining options must match a non-BASE rooted
atlas far-mask multiset, just as in the
[I103 replay](../../i103-prune/fixed/FIXED-TRIPLES.md).
When an old Cp target is saturated, its physical Cp column occupies
the unique zero far slot and is removed from that multiset before
matching it to triple columns. Its capacity for separated full-owner
blockers is at most two. Every separated owner is full and needs
at least two shared triples; separation excludes *all* two-owner
physical pairs, including Cp.

The four-owner star row uses only certified true D pairs. If the old
Cp target is known, drop its pair with h. If the Cp target is not
old, drop every h–ghost pair, a valid weakening that handles both
no Cp and the possible ghost-targeted Cp without deciding which.
The retention row with one exterior root and an independent set
of olds counts *all* physical pairs, as every such intersecting
column must be removed regardless of lone status. These are the same
two row families as I103, with no degree deficit. All integers from
an actual host satisfy the relaxation, so a rational contradiction
suffices; feasibility would not construct a host.

Run `python p21/lp/verify.py` from the dossier with Python 3 and
a C++17 compiler. The checker regenerates all 24,281 initial raw
support rows from pinned inputs, traverses all chart embeddings for
the selected chart, reconstructs chart orbits and the integer model,
and verifies each Farkas certificate exactly. It uses no LP solver
or floating point.

| Chart | Exact contradictory representatives |
|---|---:|
| 7 | 99 |
| 13 | 1,270 |
| 15 | 1,120 |
| 18 | 668 |
| 19 | 3,269 |
| 20 | 54 |
| 26 | 228 |
| 35 | 1,578 |
| **Total** | **8,286** |

These charts force a BASE receiver with the original shared capacity
rules, as do the four empty projected charts. This completes the old-unmarked P21 multi-loss branch on all
twelve charts. The [prior exact reductions](../../multi-loss/README.md)
excluded P22 and all old-unmarked losses greater than two.
The [previous at-most-one-loss proof](../../sole-unmark/README.md)
therefore combines with this result to give a capacity-safe charge
when the sole unmarked owner is old, regardless of loss. The
ghost-unmarked P21 multi-loss branch is not covered here. The
graph reduction and certificate program are not end-to-end Lean;
the result does not prove order 62.
