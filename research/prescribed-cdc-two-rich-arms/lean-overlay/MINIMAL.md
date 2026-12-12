# Ordinary Lean monotone closure overlay for the two-horizontal-arm theorem

The 12 listed minima represent an independent upward-closed
relaxation of the three-label profile recurrence, with equal support
tags. Every tagged leaf contains its own minimum. The fork operation
is monotone under inclusion in each input, and the output tag is
the union of the input tags. Therefore the checked 144 fork products
of minima imply that every actual tagged rooted profile, at arbitrary
depth, contains at least one listed minimum by structural induction.
Every listed minimum supporting x and y passes all four pair-anchor
terminal tests. Adding attainable points cannot spoil an existential
terminal test. This proves the unconditional two-H case without
needing to trust the 83-state exact enumeration.

Lean ordinary decide checks leaf inclusion, all 144 relaxed
closures, and all minimum terminal tests; the general structural
induction and gluing are written in this overlay and base packet.
The exact-count and exceptional-shape claims in the base packet are
still separately replayed by its two exhaustive programs.
