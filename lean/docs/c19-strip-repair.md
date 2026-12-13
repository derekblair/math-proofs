# Exact optimum of the 40-anchor C₁₉ wide strip repair (PR #142)

**[PROVED]** All 4 modules in [`lean/MathProofs/C19StripRepair/`](../MathProofs/C19StripRepair/) are kernel-checked at Lean 4.35.0 + Mathlib `56a005855` with `-DwarningAsError=true`. Their only axioms are `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero `native_decide`, and zero `set_option` overrides. All finite cover and OBBT certificate checks reduce directly inside Lean's kernel via `rfl` and `decide`.

## Headline statements

Let `G = Circ(ℤ/21; ±1, ±2, ±3)`, `H = G ⊠ C₁₉`, and `graphGH = G ⊠ H` on `Fin 21 × (Fin 21 × Fin 19)`. Let `strip47` be the explicit 47-word independent strip in `H` from `strip47.txt`, `seedSet = {0, 4, 8, 12, 16} × strip47` (size `235`), `repairAnchors` the `40` anchors with `(x - 11) mod 21 < 18`, and `frozenVerts = {0, 4, 8, 12, 16} × (strip47 \ repairAnchors)` (size `35`).

| Theorem | Statement |
|---|---|
| `C19StripRepair.alpha_circ21_le_five` | Every independent set in `Circ(ℤ/21; ±1, ±2, ±3)` has size at most `5`. |
| `C19StripRepair.box_load_le_five` | Every `4 × 2` closed-conflict box in `H` contains at most `5` vertices of any independent set `S` in `graphGH`. |
| `C19StripRepair.repair_outside_K_zero` | Every independent set `S` in `graphGH` extending `frozenVerts` has zero local multiplicity outside the 277-point unfrozen support `K` (`supportK_card : card = 277`). |
| `C19StripRepair.c19_no_local_201` | Every independent set `S` in `graphGH` with `frozenVerts ⊆ S` satisfies `(S \ frozenVerts).card ≤ 200`. |
| `C19StripRepair.c19_strip_repair_upper` | Every independent set `S` in `graphGH` with `frozenVerts ⊆ S` satisfies `S.card ≤ 235` and `(S \ frozenVerts).card ≤ 200`. |
| `C19StripRepair.c19_strip_repair_exact_optimum` | `seedSet` is a valid independent set extending `frozenVerts` with `seedSet.card = 235` and `(seedSet \ frozenVerts).card = 200`, and no valid repair exceeds `235` total / `200` local words. |

## Proof map

All modules live under `lean/MathProofs/C19StripRepair/` and are imported by the default target via `lean/Mathproofs.lean`.

| Module | Role |
|---|---|
| `Graph` | Graph definitions `circ21`, `confH`, `graphGH`, `boxContains`, double-counting proofs `alpha_circ21_le_five` and `box_load_le_five`, explicit `strip47`, `seedSet` (235 words), `frozenVerts` (35 words), `inK` (`supportK_card = 277`), `seedSet_isIndepSet`, and `repair_outside_K_zero`. |
| `CertEngine` | Depth-5 binary tree `RowTree` (21 packed 19-cell base-64 rows), exact equivalence with `Finset.univ` sums (`totalWeight_eq_sum`, `boxSumAt_eq_sum`, `double_count_rowTree`), cover soundness (`cover_slack_identity`, `cover_forces_zero`, `cover_forces_sat`, `checkCover_sound`, `checkForbTree_sound`, `isForcedSatByCovers_sound`), and OBBT linear-combination + integer-rounding soundness (`obbt_main_ineq`, `checkOBBTChain_sound`). |
| `CertData` | The 24 active box covers extracted verbatim from `FACE-COVERS.in` (forcing all 48 forbidden fibers used by OBBT and the two saturated faces `(12, 0)` and `(17, 9)`) and all 12 exact integer OBBT certificates from `OBBT-CERTS.in`, verified purely in Lean's kernel by `rfl` (`activeCovers_valid`, `forbTree_valid`, `satBox29_valid`, `satBox46_valid`, `obbtCerts_valid`). |
| `Main` | `c19_no_local_201`, `c19_strip_repair_upper`, `c19_strip_repair_exact_optimum`. |

## Scope and preserved dossier

- **Local repair optimum only.** This theorem proves the exact optimum (`200` local / `235` total) for repairs of `seedSet` holding `frozenVerts` fixed. It does not establish a global upper bound on `α(G² ⊠ C₁₉)` and does not improve the global interval `235–245`.
- The original exact Python certificate files under `research/verified-combinatorics-frontiers/c19-strip-repair/` remain unmodified (all 8 checksums in `MANIFEST.sha256` intact and replayed via `replay.sh`).
- The accompanying preprint is [`preprints/verified-combinatorics-frontiers/paper.tex`](../../preprints/verified-combinatorics-frontiers/paper.tex); full verification logs are in [`VERIFY-142.md`](../../VERIFY-142.md).
