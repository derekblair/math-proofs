# Radius eleven for the gain-five 238-vertex starter

For the seven-sheet weighted K4 lift with lengths `(1,1,2,2,1,29)` and
gains `(1,1,5)`, a simple cubic matching completion avoiding C4, C8,
C16 and C32 differs from every deck-invariant reference by at least
twelve removed matching edges (symmetric difference at least
twenty-four). This is fixed and finite, not unrestricted
Erdős–Gyárfás and not a Lean proof.

Only exactly eleven new removals need be considered, by the previous
radius-ten theorem. Robust thirteen excludes configurations with fewer
than four touched orbits or more than seven deletions in any pair of
reference orbits. In particular, every single orbit loses at most six.
An orbit with a one-orbit cycle loses all seven, so is excluded; a
strict unary loses at least seven and is also excluded. A strict
two-orbit certificate requiring seven losses must now be kept as a
scalar demand rather than an outright exclusion. Two different phase
rows on a pair, however, induce an alternating 14-cycle on their
deletion variables: its only size-seven vertex covers are its two
bipartition classes, already ruled out by the single-orbit cap. The
three-orbit cuts apply exactly as in THREE-PAIR-CAP.md.

The 197,222 higher support certificates are literal cycles in the
protected graph plus their orbit lists. Each cycle uses exactly one
edge from each of its listed reference orbits (the verifier checks
that covering its translated cycles requires seven losses). A subset
of selected reference orbits satisfying any such support must lose at
least seven edges; strict pair supports likewise require seven, and
soft supports require four. Given a strict support of size at most
four, at most four deletions occur outside it. The finite search
enumerates the internal loss counts under the pair cap, then tests
outside deficits; omitted outside constraints only relax that test.
When no strict support of arity at most four has appeared the search
is also allowed to relax the loss test. A failed relaxed test never
rules out a feasible actual completion.

The replay regenerates and independently validates unary, binary and
three-orbit witness families, then checks all the literal higher
families before performing a static finite reference-matching scan.
The final scan does not generate any additional cycle clauses. The
complementary robust-thirteen premise has its separate existing replay.
