# An exact table for repeated paired-cut demand queries

This is an independently replayable implementation improvement for
the marked-tree proof's clipped paired cut algebra. It is not itself
a graph conjecture result or a claim of literature priority.

At clipping threshold B let a capacity record be a Pareto-maximal set
of pairs (a,b) with 0≤a,b≤B and |a−b|≤1. The only incomparable pairs
in this diagonal band are (i,i+1) and (i+1,i); a third incomparable
pair is impossible. Hence there are exactly 4B+2 cap codes: empty,
3B+1 singletons, and B two-element antichains. Ordinary Lean proves
that structural fact and that the clipped min operation stays in the
band. The final weak-cut check of a single cap can also be tested
directly against its candidate, without constructing a whole demand:
Lean verifies this abstract monotonicity equivalence.

For each paired local cut, the old-five query encounters two physical
placements of an omitted mark. Let R0,R1 be the fixed opposing caps and
S0,S1 the corresponding known companion-arm caps. Candidate costs for
the free arm are singleton pairs d=(a,b); the admissibility test in
each placement is whether the clipped fork cap of d with Sx can
balance Rx to threshold B in both costs. Test both placements for the
same d. A sentinel for R0 skips a vacuous empty cut. The returned
demand is the maximal antichain of pairs (B−a,B−b) from the valid d.

These outcomes depend on just four bounded cap codes. Precompute a
flat table with (q+1)q³ entries where q=4B+2, and read one cell per
demand instead of scanning all 3B+1 singleton options. Incremental
Pareto trimming uses a frontier of size at most two. In a unit-cost
word model, the exhaustive table costs O(B⁵) time and O(B⁴) cells,
and changes the online scan from O(B) to O(1) per cut word; this is
for many queries at a fixed threshold B, not an overall graph solver
bound. At B=4, 110,808 byte entries fit the geometry kernel's table.

The standalone replay independently evaluates all 110,808 entries
at B=4 and all 474,552 at B=6 by direct raw capacity arithmetic, then
compares the two procedures over 262,144 deterministic benchmark
queries for each threshold. Wall-clock values are illustrative only
and are deliberately not part of the expected transcript. The Lean
files check the structural and monotone lemmas; the numeric table
replay is C++. Run `./replay.sh` with a C++20 compiler and Lean 4.27.
