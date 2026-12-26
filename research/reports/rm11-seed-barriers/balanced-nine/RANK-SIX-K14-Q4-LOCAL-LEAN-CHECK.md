# Lean check for the last size-fourteen quota-four scalar chart

This standalone check proves the arithmetic contradiction for the
fixed paired coefficient table with active count 14, zero quota
four, direction 61 and phase zero. The local palette bound sums to
512, while the necessary energy and alignment imply 448.

The checked theorem is `BalancedNineRankSix.q4LastModeImpossible`.
Its two moment identities and the literal coefficient table are
inputs to the local argument. The Boolean-function reduction,
the other chart cases and the full balanced-nine conjecture are
not formalized by this file. It does not count as a solved open
problem.

Pinned kernel: Lean 4.34.1 (commit
`5045d0056413266e57c625dcd7c365b10e377c52`); Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. With those compiled
imports on LEAN_PATH, run
`lean --trust=0 -DwarningAsError=true --stdin < M25K14LastMode.lean`.
The run exited 0, with the following axiom output:

```
'BalancedNineRankSix.q4LastModeImpossible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Source SHA-256:
`3836c02940224a753141587281e73bee4f944a2842610c8cb3fc7513f23c8554`.
