# Common edge: overlap-one (2,5) versus disjoint small

Consider a robust six-mark tree without a flow and a common edge
in all six label Steiner subtrees. The two exterior arms at one
endpoint have sizes 2 and 5 with overlap one; the opposite
endpoint has disjoint exterior supports (2,4) or (3,3). Every
exterior arm is proper, and both partnered unions are all six
labels. Therefore the common intersection is just the edge.
We exclude this geometry for any five-supported arm, assuming
the established exact four/five-mark rooted catalogues and
robust relative five-mark theorem. In a true obstruction a
pure pair period cannot occur in any actual rooted arm, because
one can merge the pair, solve the smaller robust quotient,
and restore the prescribed split via the period.

Normalize the 2-arm support to {0,1} and the 5-arm to all
but 0, with 1 shared. Up to permutations of labels 2..5:
a disjoint 2+4 opposing endpoint uses one of 2-sets 3,5,6,12,
depending on whether it contains labels 0 and 1 or just one
of them or neither; a disjoint 3+3 opposing endpoint chooses
the 3-set containing 0, masks 7 and 13. The fixed pair and
the opposite selected support are respected in the literal
five-arm orientation stabilizer.

For each literal thin five-arm profile, and each of the
three exact nonfull, no-pure-period two-arm profiles, compile
the entire physical side after giving the two exterior arms
stems 3 and 2 respectively. Apply the appropriate palette
and XOR at the shared mark; include the global swap of 2 and
3. The sixth physical coordinate is forced by conservation.
Compile paired cut costs with the clipped min-plus rule
under the same label assignment at the shared mark. Group
both ends by singleton cut envelopes; if even those upper
bounds cannot achieve robustness, discard the corresponding
Cartesian product. In all six geometry roles, every
singleton-cut eligible literal pair intersects in color.

For a rich five-arm, fix the known two-arm and the fully
compiled opposite endpoint. A candidate normalized five-arm
point is excluded iff some point of the known two-arm, after
rotation and XOR, yields a matching color with the opposite
side. The global palette-swapped orientation is already
covered by the opposite side's palette invariance. Intersect
the permissible mask with its normalized tau image. For a
given paired local cut mask enumerate all adjacent clipped
candidate cost pairs; require robustness after combining with
the known two-arm for both placements of the omitted label 0.
The exact two-terminal scalar projection theorem also bounds
the admissible cut pairs when a scalar color is missing.
Use antichains of complements of minimal cut demands.
Independent full-coordinate Python rechecks all entries
of 181 literal color-mask and cut-demand fixtures.

The 5,423 literal surviving target masks have 886 canonical
roots. If the unknown arm has inherited richness, follow
its unique chain to a first rich birth. Two rich children
would produce a pure-period full profile. Each thin side
twig is covered by a same-support lower color stencil with
a conservative upper cut envelope. Inverting the exact
color fork on the entire lower stencil and clipping the
paired lower cut demands gives a non-increasing mask
closure; saturate equal sizes before descending. V-only
targets need only direct births, since all true inherited
rich profiles have a horizontal row. Test both direct and
inherited terminal births, including both rich axes at roots.

There are 2,844 reverse states and 2,369,617,587 terminal
comparisons to exact first-rich-birth profiles. 7,812 pass
color containment, none passes the paired cut demands. This
completes the stated geometry, not other opposing supports
or an arbitrary six-mark common core. ReverseCut.lean is
ordinary local cut algebra; the broad finite scan is C++.

Run the source-only replay from adjacent exact four/five-mark
source packets, or pass the joined five- and four-mark
catalogues in that order.
