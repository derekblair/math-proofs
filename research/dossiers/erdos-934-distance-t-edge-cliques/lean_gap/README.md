# lean_gap: pinned headline statement (OPEN GAP, one `sorry`, 0 proved)

`E934Headline.lean` states, in Lean 4 / Mathlib, the headline of PR #310 (paper Theorem `thm:lat`):
for 3 <= t <= 200, every t-strong clique E of a graph G with max degree <= Delta has |E| <= (3/2 - 10^-(0.31 t + 7)) * Delta^t.

- It contains exactly one `sorry`. **0 of the headline is proved in Lean.**
- It is outside `lean/` and outside every lake target, so the sorry-free `Mathproofs` package does not build it. Keep it that way.
- Not elaborated in the commit that added it; the statement still needs a Lean check at v4.34.1 / Mathlib d13f23b7.
- Convention: a t-strong clique is a set of edges of G, any two distinct ones having endpoints joined by a walk of length <= t - 1 (same as the `hcl` hypothesis of `Erdos934SmallDelta.lean`, paper section 1.1, DSN/CCJK). The constant is the **uniform** one that the exact-rational check certifies for every t in 3..200 (`../scripts/exact_rerun/`), not the per-t table.
- The Lean-verified part of #310 is only `lean/Mathproofs/Combinatorics/Erdos934SmallDelta.lean` (t = 4, Delta <= 5).
- Side conditions the headline relies on are listed in `../SIDE_CONDITIONS.md`.
