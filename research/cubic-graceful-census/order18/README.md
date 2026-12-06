# Exact graceful witness census for connected cubic graphs on 18 vertices

This is a finite positive-label census, not a proof that every
connected cubic graph is graceful. Knuth's conjecture is recorded
in [Gallian's Nov. 2026 survey, §1](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf).
The survey records Knuth through 14 vertices; [George Clare
Kennedy's primary 2021 honors-project record](https://digitalcommons.macalester.edu/mathcs_honors/54/)
explicitly reports through 16 vertices, improving that cutoff. I
did not identify an earlier exact positive census through 18 in
the sources checked, but this is not an exhaustive priority claim.
Knuth and Dobbelaere's [OEIS A337965](https://oeis.org/A337965)
counts graceful cubic labelings, which is a different target from
verifying at least one for every connected isomorphism class.

## Corpus and independent coverage

`cubic18.g6` is the output of McKay's nauty `geng -cd3D3 18 27`.
Here `-c` means connected and the minimum and maximum degree are
both three. The graph6 simple graph format encodes exactly one
upper-triangle bit per unordered pair, with no loops or parallel
edges. The exact archive was produced with McKay's source from the
public [cando-developers/nauty mirror](https://github.com/cando-developers/nauty),
verified against API git blob IDs, with notices preserved. The
author's [nauty homepage](https://pallini.di.uniroma1.it/) describes
the complete up-to-isomorphism generator. The source-first replay
below uses nauty as an external tool and does not vendor it. The
source blob IDs used for the independent run are recorded separately.

The entire catalogue was independently parsed by `verify.py`,
checking simplicity, cubic degree and connectivity. Moreover
`distinct.cpp` independently canonicalizes every graph and
verifies pairwise non-isomorphism without calling nauty. Its
equitable refinement sorts keys consisting of the vertex's old
color and the sorted multiset of its neighbors' colors. This
only splits classes. On a stable nondiscrete partition it picks a
smallest nonsingleton class (ordered color breaks ties) and
branches on individualizing every vertex in that class. The
lexicographic minimum adjacency code over the discrete leaves
is invariant under isomorphism because an isomorphism preserves
keys and gives a corresponding branch at every step.
Equality of leaf codes conversely explicitly reconstructs an
isomorphism. Thus identical canonical codes exactly characterize
isomorphism. The checker counted 41,301 classes, agreeing with
the independent exact count in [Brinkmann–Goedgebeur–McKay 2011,
Table 1](https://dmtcs.episciences.org/articles/551/download).
Even without relying on geng's no-duplication property, this
independent cardinality match certifies complete coverage of the
connected simple cubic isomorphism classes of order 18.

## Witnesses

For each of 41,301 catalogue rows, `labels18.txt` gives the exact
graph6 code followed by 18 distinct integers in [0,27]. Its 27
edge absolute differences are the numbers 1 through 27 exactly
once. The independent `verify.py` zips both full input streams
in order and fails closed on a row missing, duplicated, changed,
or having incorrect labels. Every row was accepted.

The `search.cpp` solver is only a producer. It fixes the maximum
difference 27 at some graph edge and reduces complementary
labelings, then branches on a small vertex-label domain or an
unrealized edge difference. An initial 100,000-node cap left
exactly one unknown; a larger search found its positive witness
at 112,698 nodes. A solver cap or failure is not a counterexample.
The final census relies only on validated positive labels.

## Replay

Set GENG to the path to nauty's geng and run `bash replay.sh`. This
source-first replay regenerates the entire graph catalogue and witness
table, checks both data hashes, independently checks the labels and
the 41,301 isomorphism classes, and leaves no generated data in the
source directory. The independent producer can also be run with a larger
cap, but no censused graph requires it. The source and optional Lean
controls do not include the multi-megabyte generated tables.


`GracefulCheck.lean` defines and proves soundness of a numerical
certificate checker for explicit edge and label encodings. This
is separate from the corpus-generation and isomorphism/count proof
and is not a formalization of the unbounded conjecture.

## Lean kernel control

Lean 4.27 plus matching mathlib verifies `covers_all_differences`:
for any accepted numeric certificate, the differences are a
permutation of 1,...,m, alongside the checked label uniqueness and
range facts in the certificate predicate. A representative batch
of 64 distinct order-18 labels is then checked using ordinary
`by decide +kernel`, without native compilation or `sorry`.
The full 41,301-row corpus uses the independent Python exact
verifier, not an end-to-end Lean check.

To replay the 64-row Lean control, compile `GracefulCheck.lean`
to `GracefulCheck.olean`, add your matching mathlib path and the
current directory to LEAN_PATH, and run
`lean lean18/Rows0000.lean`. `python make_lean.py 64 64 18`
regenerates the control from the validated catalogue. Larger Lean
batches are intentionally not claimed verified.
