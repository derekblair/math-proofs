# Erdős–Gyárfás: Sharp dyadic cycle bound `32` for all linear `C₃` lifts of `K₃,₃` and `Q₃`

**[PROVED]** The headline results of PR #144 are unconditionally kernel-checked in [LinearC3/Main.lean](../MathProofs/ErdosGyarfas/LinearC3/Main.lean) and re-exported by [LinearC3.lean](../MathProofs/ErdosGyarfas/LinearC3.lean) (plus companion terminal-residue lemmas in [TerminalResidues.lean](../MathProofs/ErdosGyarfas/TerminalResidues.lean)). Every theorem uses only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero `admit`, and zero `native_decide`.

## Public theorem summary

All public theorems live in namespace `EGLinearC3` (built by the default target via `lean/Mathproofs.lean`):

- **`k33_linear_c3_bound` / `q3_linear_c3_bound`** and **`k33_linear_c3_isCycle` / `q3_linear_c3_isCycle`**:
  For any field `K`, any `K`-vector space `V` (finite- or infinite-dimensional), any `K`-linear map `T : V →ₗ[K] V` with `T³ = I`, and any symmetric voltage assignment `α` on `K₃,₃` or `Q₃` into `V ⋊_T C₃`, the regular voltage lift `voltageLift B α hα` (including disconnected lifts) contains a simple cycle (`SimpleGraph.Walk.IsCycle`) of length `4`, `8`, `16`, or `32`.
- **`k33_abelian_c3_bound` / `q3_abelian_c3_bound`**, **`k33_coprime_abelian_c3_bound` / `q3_coprime_abelian_c3_bound`**, and **`k33_coprime_abelian_c3_isCycle` / `q3_coprime_abelian_c3_isCycle`**:
  The same upper bound `{4, 8, 16, 32}` holds for any additive abelian group `A` on which multiplication by `3` is bijective and multiplication by `{2, 5, 7, 13, 19, 31}` is injective — in particular, any finite abelian group `A` whose cardinality is coprime to `2 * 3 * 5 * 7 * 13 * 19 * 31` — and any automorphism `T` of `A` with `T³ = I`.
- **`k33_scalar_translation_bound` / `q3_scalar_translation_bound`**:
  Special case for scalar `C₃`-actions `v ↦ ω • v` (`ω³ = 1` in any field `K`) on any `K`-vector space `V` (covering `research/erdos-gyarfas/modular-covers/affine-prime/ALL-SCALAR-TRANSLATIONS.md`).
- **`k33_sharpness_32` / `q3_sharpness_32`**:
  Explicit connected regular voltage lifts `sharpK33Graph` (`K₃,₃` lifted by `𝔽₁₃₉ ⋊₄₂ C₃`, `2,502` vertices) and `sharpQ3Graph` (`Q₃` lifted by `𝔽₁₀₃ ⋊₄₆ C₃`, `2,472` vertices) are proved `SimpleGraph.Connected`, proved to contain no simple cycle of length `4`, `8`, or `16`, and proved to contain a simple cycle of length `32`.
- **Companion module `MathProofs.ErdosGyarfas.TerminalResidues`** (namespace `EGTerminalResidues`):
  Ports the three algebraic residue lemmas (`three_arcs`, `theta_same_arc`, `theta_distinct_arcs`, plus `two_mul_eq_zero_zmod`) from `research/erdos-gyarfas/modular-covers/terminal-residues/TerminalResidues.lean`, together with the longest-path chorded-cycle obstruction (`exists_theta_cycles_of_minDegree_ge_three`, `theta_unit_branch_not_all_dvd`, `exists_simple_cycle_not_dvd_of_minDegree_ge_three`) proving that every nonempty finite simple graph of minimum degree at least `3` has a simple cycle whose length is not divisible by any given odd integer `m > 1`.

## Proof map

| Module | Role |
|---|---|
| `LinearC3/Collision` | Soundness kernel `Certificate.sound` / `Certificate.sound_of_cover` and equivalence between `HasSimpleCycle` and Mathlib `SimpleGraph.Walk.IsCycle` |
| `LinearC3/Base` | Concrete graphs `K33` and `Q3`, spanning-tree chord orderings, base-3 quotient digits, and canonical quotient predicate `IsCanonicalQ` |
| `LinearC3/VoltageLift` | `C3Action`, semidirect product `SemidirectC3`, `voltageLift`, gauge and conjugation invariance, injective-homomorphism pullback, explicit spanning-tree gauges `gauge_reduction_K33`/`Q3`, and quotient-inversion symmetry `reduce_to_canonicalQ` |
| `LinearC3/Algebra` | `MulInj`/`MulBij`, smooth prime-mask injectivity `mulInj_of_isSmoothMask`, `3`-invertible splitting `exists_split_of_mulBij_three`, `EisModP` (`p ∈ {2, 5}`), split-prime Lagrange idempotents `exists_triple_embedding` (`p ∈ {7, 13, 19, 31}`), and characteristic-3 `J₃` embedding `exists_jordan3_embedding` |
| `LinearC3/WalkKernel` | Shared 3-bit walk unpacker, link decoder, and lifted-walk soundness (`liftedVert_closes`, `liftedGroup_exp`) |
| `LinearC3/GenericKernel` | Zero-GCD integer-cleared Eisenstein flat-table verifier `checkGenCert` and soundness `checkGenCert_sound` |
| `LinearC3/FpKernel` | Shared `𝔽_p` row-table verifier `checkFpStep_sound` and canonical `𝔽_3` restriction `restrictMod3_sound` |
| `LinearC3/QuadraticKernel` | Characteristics `2, 5` verifier `checkQuadCert` (`𝔽_p` + `EisModP p`) and soundness `checkQuadCert_sound` |
| `LinearC3/TripleKernel` | Split-prime characteristics `7, 13, 19, 31` verifier `checkTripleCert` (three `𝔽_p` eigenspaces) and soundness `checkTripleCert_sound` |
| `LinearC3/Jordan3Kernel` | Characteristic `3` Jordan-3 verifier `checkJordan3Cert` and soundness `checkJordan3Cert_sound` |
| `LinearC3/Cert/GenK33{A,B}`, `GenQ3{A,B,C,D}` | 41 + 122 canonical generic certificates (906 + 2,536 nodes), each checked by pure kernel reduction (`decide +kernel`) |
| `LinearC3/Cert/Char{2,5,7,13_19_31}`, `Char3K33`, `Char3Q3{A,B}` | Characteristic-specific certificates covering all canonical quotients where a prime divides a generic pivot norm (plus all 41 + 122 canonical quotients for characteristic `3`), checked by `decide +kernel` |
| `LinearC3/Sharpness` | Connectedness, meet-in-the-middle exclusion of lengths `4, 8, 16`, and explicit `32`-cycle witnesses for `sharpK33Graph` and `sharpQ3Graph` |
| `LinearC3/Main`, `LinearC3` | Metadata coverage lemmas, characteristic dispatch, and all public theorems |
| `TerminalResidues` | Terminal-residue algebraic lemmas and longest-path `δ(G) ≥ 3` non-divisible cycle obstruction |

## Scope and unformalized companion items

- **What is proved:** All three parts of the PR #144 headline — the universal upper bound `{4, 8, 16, 32}` for all regular `V ⋊_T C₃` lifts of `K₃,₃` and `Q₃` over every field `K` and every `K`-vector space `V` (with `T³ = I`), the extension to all finite abelian groups of order coprime to `2 * 3 * 5 * 7 * 13 * 19 * 31` (and general `MulBij`/`MulInj` abelian groups), and the existence of connected lifts of both `K₃,₃` and `Q₃` attaining sharpness at `32` with no cycle of length `4`, `8`, or `16`.
- **What is NOT formalized in Lean (companion research notes only):**
  - The Menger 2-fan reduction for general 2-connected graphs in `research/erdos-gyarfas/modular-covers/terminal-residues/`;
  - The per-prime auxiliary scans at bound `≤ 16` (`affine-prime/finite.cpp`, `voltage-21/` — subsumed at bound `32` by the headline);
  - The density ratios / auxiliary witness counts in `affine-prime/witnesses.txt`.
- The preprint source is in [`preprints/erdos-gyarfas-linear-c3/`](../../preprints/erdos-gyarfas-linear-c3/) and the full audit log is in [`VERIFY-144.md`](../../VERIFY-144.md).
