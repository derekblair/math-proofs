# Nested threshold site frontier (PR #137)

**[PROVED]** `NestedThreshold.frontier` in [NestedThreshold/Main.lean](../MathProofs/NestedThreshold/Main.lean) is kernel-checked. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. It uses no `sorry`, no `native_decide` and no `decide +kernel`.

The theorem: let `c ≥ 11` be the number of disclosed sites and `f` the number of site outages, with `2f ≤ c + 1`, and write `C = c + 1`. Then:
- no valid placement of four nested threshold domains fits on fewer than `C + f` sites;
- on at most `U ≥ C + f` sites, the least number of capsule positions is `optimum C f U`.

This is the generic theorem of `GENERIC.md`. The title instance of `FRONTIER.md` (`c = 63`, `f = 6`) comes with three corollaries:

| Theorem | Statement |
|---|---|
| `frontier_63_6` | Fewer than 70 sites are infeasible. From 70 sites on, the least count is `table U`, the dossier's `PhysicalFrontier.optimum` verbatim. |
| `frontier_63_6_at_130` | 130 sites need exactly 163 positions. |
| `unrestricted_63_6`, `unrestricted_63_6_sites` | 152 positions is the least count at any site budget, and it requires 152 sites. |

`frontier_of_two_le` proves the same theorem for every `c ≥ 2`, that is, `C ≥ 3`.

## The statement

The model is defined in [Placement.lean](../MathProofs/NestedThreshold/Placement.lean). The formula is in [Envelope.lean](../MathProofs/NestedThreshold/Envelope.lean).

| Name | Meaning |
|---|---|
| `Placement S` | Thresholds `k : Fin 4 → ℕ`, and for each domain `i` the set `P i : Finset S` of sites holding one of its positions. `S` is any finite type of sites, so each site holds at most one position per domain. |
| `Reads X i` | The sites `X` hold at least `k i` positions of domain `i`. |
| `Private c` | For every domain `d` and every set `X` of at most `c` sites, `X` does not read two distinct domains other than `d`. So one disclosed domain plus `c` disclosed sites never reach the outer threshold of three of four. |
| `Recoverable f` | For every domain `d` and every set `F` of at most `f` sites, the sites outside `F` read every domain other than `d`. |
| `Valid c f` | Positive thresholds, `Private c` and `Recoverable f`. |
| `placements c f U` | The capsule counts `∑ i, #(P i)` of valid placements on a finite type of at most `U` sites. |
| `optimum C f U` | `3C + 1 + 4f` if `U < C + 2f`. Otherwise `min (3C + 4f) (max (2C + C % 2 + 4f) (max ((B + 1 - U) / 2) (B - 3U)))`, where `B = 6C + 12f`. |

`Placement.valid_iff` turns validity into the two counting conditions of the preprint (Proposition 2.6, *Reduction to counting*):
- **(A)** `k i + f ≤ #(P i)` for every domain;
- **(P)** `C ≤ k i + k j - min #(P i ∩ P j) (min (k i) (k j))` for every pair.

It also proves the covering lemma behind (P) (Lemma 2.4, *Covering two thresholds*), as `pair_iff`.

## Proof map

All modules are in `lean/MathProofs/NestedThreshold/`. They are built by the default target, through `Mathproofs.lean` and the umbrella `MathProofs/NestedThreshold.lean`.

| Module | Role |
|---|---|
| `Envelope` | The dossier's integer lemmas, carried over unchanged from `Frontier.lean` and `AllParityEnvelope.lean`: `low`, `optimum`, `lower` (five case bounds imply the optimum), `boundary_mix`, `parity_floor`, `occupancy`. |
| `Layout` | `Layout`: thresholds and the number `w T` of sites of each type `T ⊆ Fin 4`. It defines the counts `n`, `s`, `sites` and `capsules`, and `Admissible C f`, which is (A) and (P) with positive thresholds. It also writes the counts as sums over the 16 types, and `occupancy_sum` sums the per-site occupancy inequality. |
| `Placement` | The model above. `valid_iff` is the counting half of Proposition 2.6. `layout_admissible` and `placement_layout` show that valid placements and admissible layouts have the same capsule and site counts. |
| `Lower` | `Layout.lower_bound`: every admissible layout on at most `U` sites has `C + f ≤ U` and at least `optimum C f U` positions. It splits 16 ways on which domains are high (`k i ≥ C`), derives the bounds of `case_zero` … `case_four`, and closes each with `lower`. |
| `Constructions` | The layouts of the preprint's Section 5, as `Plan`s: `threeHigh`, `twoHigh`, `tripleLayout`, and `pairLayout` with the one-triple rounding repair. `attain` picks one for each regime, using `boundary_mix` in the rounding case. It needs only `C ≥ 3`. |
| `Main` | `layout_frontier` (`C ≥ 3`), `placements_eq`, `Placement.lower_bound`, `frontier_of_two_le`, `frontier`, and the title instance. |

## Scope

- **Modelling step.** The Lean model is the access structure of nested threshold sharing: which disclosed or surviving sites and domains reconstruct which outer shares. The preprint's policy is distributional. Privacy asks that the view of one domain plus `c` sites is independent of the secret. Recovery asks that the surviving positions determine it. With perfect local `k i`-of-`n i` schemes, independent randomness and a perfect 3-of-4 outer scheme, these are exactly `Private c` and `Recoverable f`; this is the first step of Proposition 2.6's proof, (i)⇔(ii). That step is a written argument and is not formalized.
- **Other material.** Only the title result is formalized: H1 (`FRONTIER.md`) and H2 (`GENERIC.md`). The pull request's pooled-ramp documents (`pooled-ramp/`) are not covered.
- **Dossier files.** The dossier's own Lean files under `research/dossiers/nested-threshold-site-frontier/` stay outside the `lean/` package, so CI does not build them. `Envelope.lean` is a built copy of their content.

The preprint is [`preprints/nested-threshold-site-frontier-December-10-2026/`](../../preprints/nested-threshold-site-frontier-December-10-2026/). `VERIFY-137.md` at the repository root records the build, axiom and replay evidence.
