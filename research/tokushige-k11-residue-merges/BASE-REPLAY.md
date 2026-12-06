# Exact replay of the inherited 491 positive ordinary tails

This reruns the symmetry-reduced exact tail checker from [the color-symmetry packet](../tokushige-k11-symmetry-tail/PROOF.md) for all 491 inherited positive ordinary shapes, rather than trusting the stored mass and envelope values. For each shape both integer bounds must equal the original atlas table. All 491 matched. The separate 135-shape unpruned replay remains in [the ordinary atlas extension](../tokushige-k11-ordinary-atlas/PROOF.md). This is a replay of the inputs used in the residue-merger certificate, not additional disjoint coverage or a Lean proof.

Run bash BASE-REPLAY.sh in this directory. It compiles into a temporary build directory and compares all exact integers with FULL-BASE.log. The proof of color-symmetry pruning and the 239-shape unpruned comparison are in the packet linked above.
