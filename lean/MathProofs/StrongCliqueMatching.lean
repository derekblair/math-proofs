import MathProofs.StrongCliqueMatching.Main
import MathProofs.StrongCliqueMatching.Sharpness

/-!
# Matchings in strong cliques

The corrected proof of Cho–Choi–Kim–Park, Lemma 4.3, in namespace `CCKP43`.

* `cckp_lemma43` constructs a cycle of length `2 * k` from `2 * k` matching edges.
* `cckp_lemma43_mathlib` bounds a matching in any strong clique in a host
  with no cycle of length `2 * k`.
* `hairyK_tight` attains the bound for all `k ≥ 3`. `k2_counterexample` explains the cutoff.

Adapted from the standalone proof in `research/dossiers/strong-clique-cckp-lemma43-lean/`.
See `lean/docs/strong-clique-matching.md` for the proof map.
-/
