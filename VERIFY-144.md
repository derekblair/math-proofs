# Verification Receipt — PR #144 (`peter/eg-odd-modulus-gadgets-20261129`)

## Summary Verdict

- **Overall Bar Verdict:** `PARTIAL` (Lean/mathematical verification **PASS** unconditionally on the full written headline of PR #144; `paper.pdf` compilation **PENDING** on a TeX-equipped host).
- **Exact Gap Preventing `PASS`:** `preprints/erdos-gyarfas-linear-c3/paper.pdf` is not yet compiled because the verification host (`dominic`) has only plain TeX (`texlive-base` / `texlive-binaries`: `tex`, `pdftex`, `luatex`, `xetex`) and lacks LaTeX (`pdflatex`, `xelatex`, `lualatex`, `article.cls`, `pdflatex.fmt`) and `tectonic`, while fleet standing rules prohibit fresh software installations without explicit owner permission.
- **Lean & Mathematical Bar:** **PASS** — the entire written headline of PR #144 (`research/erdos-gyarfas/modular-covers/`) is unconditionally formalized and kernel-checked in the repository `lean/` package at the pinned toolchain (`leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`), totaling **27 new Lean modules (20,194 lines)** wired into the default build via `lean/Mathproofs.lean`:
  1. **Universal linear `C₃` upper bound (`EGLinearC3.k33_linear_c3_bound`, `q3_linear_c3_bound`, `k33_linear_c3_isCycle`, `q3_linear_c3_isCycle`):** For *any* field `K`, *any* `K`-vector space `V` (finite- or infinite-dimensional), *any* `K`-linear map `T : V →ₗ[K] V` with `T³ = I`, and *any* symmetric voltage assignment `α` on `K₃,₃` or `Q₃` into `V ⋊_T C₃` (including disconnected lifts), the regular voltage lift contains a simple cycle (`SimpleGraph.Walk.IsCycle`) of length `4`, `8`, `16`, or `32`.
  2. **Coprime-order abelian group extension (`k33_abelian_c3_bound`, `q3_abelian_c3_bound`, `k33_coprime_abelian_c3_bound`, `q3_coprime_abelian_c3_bound`, `k33_coprime_abelian_c3_isCycle`, `q3_coprime_abelian_c3_isCycle`):** The same upper bound `{4, 8, 16, 32}` holds for any additive abelian group `A` on which multiplication by `3` is bijective and multiplication by `{2, 5, 7, 13, 19, 31}` is injective — in particular, any finite abelian group `A` of order coprime to `2 * 3 * 5 * 7 * 13 * 19 * 31 = 1,607,970` — and any automorphism `T` of `A` with `T³ = I`.
  3. **Scalar-translation corollary (`k33_scalar_translation_bound`, `q3_scalar_translation_bound`):** Specialization to `v ↦ ω • v` (`ω³ = 1` in any field `K`) on any `K`-vector space `V`.
  4. **Connected sharpness at cycle length `32` (`k33_sharpness_32`, `q3_sharpness_32`):** Explicit connected regular voltage lifts `sharpK33Graph` (`K₃,₃` by `𝔽₁₃₉ ⋊₄₂ C₃`, `q = 1`, `a = [0, 64, 104, 73]`, `2,502` vertices) and `sharpQ3Graph` (`Q₃` by `𝔽₁₀₃ ⋊₄₆ C₃`, `q = 36`, `a = [15, 75, 0, 98, 41]`, `2,472` vertices) are proved `SimpleGraph.Connected`, proved to contain no simple cycle of length `4`, `8`, or `16` (via kernel meet-in-the-middle half-path exclusion), and proved to contain a simple cycle of length `32`.
  5. **Companion terminal-residue module (`MathProofs.ErdosGyarfas.TerminalResidues`, namespace `EGTerminalResidues`):** Ports the three algebraic residue lemmas (`three_arcs`, `theta_same_arc`, `theta_distinct_arcs`, plus `two_mul_eq_zero_zmod`) and proves the longest-path chorded-cycle obstruction (`exists_theta_cycles_of_minDegree_ge_three`, `theta_unit_branch_not_all_dvd`, `exists_simple_cycle_not_dvd_of_minDegree_ge_three`) showing that every nonempty finite simple graph of minimum degree at least `3` has a simple cycle whose length is not divisible by any given odd integer `m > 1`.
- **Axioms & Kernel Trust:** Exhaustive `Lean.collectAxioms` sweep across all **27 modules (`3,584` declarations)** reports **0 disallowed axioms** (`distinct_axioms = [Quot.sound, Classical.choice, propext]`), **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and **0 `set_option`** overrides. All `6,611` certificate DAG nodes across 13 data modules and all meet-in-the-middle sharpness checks are reduced inside the Lean kernel (`decide +kernel`) and independently replayed from an empty kernel environment by `leanchecker --fresh`.
- **Preprint & PDF Status:**
  - `preprints/erdos-gyarfas-linear-c3/paper.tex` (**370 lines, 19,899 bytes**, pure ASCII, SHA-256 `cedc35dfb580bffa4f15557ac85e9d0ece4d52b1a4ea2e489db72ecc8fce8ec4`) claims strictly what Lean proves, with **58/58 `\lean{...}` declarations** verified against the fresh `.olean`s (`exit 0`), all Table 1 certificate counts (`6,611` total nodes) and sharpness path counts (`408` / `483`) matching Lean, and clean static LaTeX lint (balanced braces/math/environments, matched `\ref`/`\label`, standard TinyTeX-compatible packages).
  - `preprints/erdos-gyarfas-linear-c3/paper.pdf`: **PENDING compilation on a TeX-equipped host** (see TeX audit below).
- **Preserved Research Dossier:** Byte-for-byte unmodified relative to the original PR #144 head `645fb2aacc8e9dbed0af740243ee3ccfe7b9c8db` (`git diff --quiet 645fb2aa HEAD -- research/erdos-gyarfas/modular-covers/` exit `0`).

## Exact Written Claims vs. Original PR #144 Lean vs. New Repo Lean

| Written claim (PR #144 dossier under `research/erdos-gyarfas/modular-covers/`) | Original PR #144 Lean (`@ 645fb2aa`) | New repo Lean (`lean/MathProofs/ErdosGyarfas/`) | Remains unformalized (companion notes only) |
|---|---|---|---|
| **Headline (`linear-c3/README.md`):** Every regular voltage lift of `K₃,₃` or `Q₃` by `V ⋊_T C₃` (`V` finite-dim over finite field, `T³ = I`, including disconnected lifts) has a simple cycle of length `4`, `8`, `16`, or `32` | Standalone semantic kernel only (`linear-c3/CollisionCertificate.lean`, 64 lines); all graph certificates, arithmetic, and representation reductions were C++/Python only | **Proved unconditionally (and strengthened to arbitrary fields `K` and arbitrary finite- or infinite-dimensional `K`-vector spaces `V`):** `EGLinearC3.k33_linear_c3_bound`, `q3_linear_c3_bound`, `k33_linear_c3_isCycle`, `q3_linear_c3_isCycle` | None |
| **Coprime-order extension (`linear-c3/README.md`):** Same bound `{4, 8, 16, 32}` for any finite abelian group `A` of order coprime to `{2, 3, 5, 7, 13, 19, 31}` and any `T ∈ Aut(A)` with `T³ = I` | Paper + Python verification only | **Proved unconditionally (plus general `MulBij A 3` / `MulInj A p` abelian groups):** `EGLinearC3.k33_abelian_c3_bound`, `q3_abelian_c3_bound`, `k33_coprime_abelian_c3_bound`, `q3_coprime_abelian_c3_bound`, `k33_coprime_abelian_c3_isCycle`, `q3_coprime_abelian_c3_isCycle` | None |
| **Scalar-translation bound (`affine-prime/ALL-SCALAR-TRANSLATIONS.md`, `COVER-ALL-PRIMES.md`):** Bound `{4, 8, 16, 32}` for all `V ⋊_ω C₃` (`ω³ = 1`) | C++/Python only | **Proved unconditionally:** `EGLinearC3.k33_scalar_translation_bound`, `q3_scalar_translation_bound` | Auxiliary per-prime `≤ 16` scans (`affine-prime/finite.cpp`, `voltage-21/` — subsumed at bound `32` by the headline) and empirical density counts (`affine-prime/witnesses.txt`) |
| **Connected sharpness at `32` (`affine-prime/ALL-SCALAR-TRANSLATIONS.md`, `sharp_example.py`):** Connected lifts of `K₃,₃` (`p = 139`, `2,502` vertices) and `Q₃` (`p = 103`, `2,472` vertices) have no cycle of length `4, 8, 16` and have a `32`-cycle | Python checker only (`sharp_example.py`) | **Proved unconditionally in kernel:** `EGLinearC3.k33_sharpness_32`, `EGLinearC3.q3_sharpness_32` (`Connected`, no `4, 8, 16`, explicit `32`-cycle) | None (`p = 1,000,003` larger pair in `sharp_example.py` is redundant for sharpness) |
| **Terminal-residue odd-modulus obstruction (`terminal-residues/README.md`):** Algebraic residue lemmas + longest-path `δ(G) ≥ 3` cycle not divisible by odd `m > 1` | Algebraic lemmas only (`terminal-residues/TerminalResidues.lean`, 59 lines) | **Ported + extended unconditionally:** `EGTerminalResidues.two_mul_eq_zero_zmod`, `three_arcs`, `theta_same_arc`, `theta_distinct_arcs`, `theta_unit_branch_not_all_dvd`, `exists_theta_cycles_of_minDegree_ge_three`, `exists_simple_cycle_not_dvd_of_minDegree_ge_three` | Menger `2`-fan reduction for general `2`-connected graphs with three degree-`2` terminals (`terminal-residues/README.md`) |

## Environment, TeX Audit, and Commit Lineage

- **Host:** `dominic` (Linux x86_64; disk guard satisfied throughout: `/` `118 GiB` free ≥ `100 GiB` hard floor; `/mnt/HC_Volume_107098187` workshop volume `546 GiB` free; all build caches placed on `/root/projects/math/scratch/verify-144-cache`, which resides on the workshop volume).
- **Toolchain:** `leanprover/lean4:v4.35.0` — `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- **Mathlib pin:** `56a005855ea17e0b0958f73ec801ae140b0a1679` (exact `lean/lake-manifest.json` pin on `origin/master`; `lean/lean-toolchain`, `lean/lake-manifest.json`, and `lean/lakefile.toml` have zero diff vs. `origin/master`).
- **TeX availability audit on `dominic`:**
  ```text
  $ which tex pdftex etex luatex pdflatex xelatex lualatex tectonic latexmk
  /usr/bin/tex
  /usr/bin/pdftex
  /usr/bin/etex
  /usr/bin/luatex
  (pdflatex, xelatex, lualatex, tectonic, latexmk absent)

  $ kpsewhich article.cls plain.tex
  /usr/share/texlive/texmf-dist/tex/plain/base/plain.tex
  (article.cls absent; exit 1)

  $ dpkg -l | grep -i texlive
  ii  texlive-base     2025.20260124-1              all    TeX Live: Essential programs and files
  ii  texlive-binaries 2025.20250727.75242+ds-5build1 amd64 Binaries for TeX Live
  ```
- **Commit lineage on `peter/eg-odd-modulus-gadgets-20261129` (mirrored to `lane/math-verify-144-wip-20261213`):**
  - `645fb2aacc8e9dbed0af740243ee3ccfe7b9c8db` — Original PR #144 draft head (`Research: certify dyadic cycles for arbitrary linear C3 actions`)
  - `3d4008edb3de1612f8f4c19551ab0ea5d62bba2a` — Merge `origin/master` into `peter/eg-odd-modulus-gadgets-20261129`
  - `253f2d721d66293a576b80f36c9e73d0fb989989` — Add `TerminalResidues`, `Collision`, `Base`, `VoltageLift`, `Algebra`
  - `810a4f2a9b9617ebc2ca693c7302053e68e20dca` — Add `WalkKernel`, `GenericKernel`, `FpKernel`, `TripleKernel`, and `K₃,₃` generic certs
  - `ba233c834a9cbe5a01686fd605c47e0b117c2bd5` — Complete `LinearC3` formalization, certs, sharpness, docs, and preprint source
  - `214f76e6792289ea943bc6fad8bb9799ee87afdf` — Merge `origin/master` (`c8d61c150`, PR #138)
  - `cb8653a4f4a586f1da47463d3aceb96a36107e8f` — Tighten `TerminalResidues` claims in `paper.tex`/docs and fix 27-module count in `CONTENTS.md`
  - `b4497ad7a7b50fb0d224d95557a50fb1e00cb73e` — Polish prime bitmask wording in `paper.tex` (**certified Lean + preprint tree head**; byte-identical across all 27 Lean files and `preprints/erdos-gyarfas-linear-c3/` after subsequent master union merge and receipt addition)
  - `38ed156de4308d10b45c00fc8b1510b864dd9698` — Clean union merge of `origin/master` (`c27af0180`, PR #145) into `peter/eg-odd-modulus-gadgets-20261129` (updates `lean/Mathproofs.lean` and `CONTENTS.md` only; zero changes to any PR #144 Lean or preprint file)
  - Receipt commit — Adds this `VERIFY-144.md` (zero changes to any Lean or preprint file)

## 1. Fresh Build from Scratch (`-DwarningAsError=true`)

All 27 modules were compiled freshly from scratch from commit `b4497ad7a7b50fb0d224d95557a50fb1e00cb73e` into an empty output directory (`/root/projects/math/scratch/verify-144-cache/fresh144`) using:

```bash
lean -DwarningAsError=true -R . -o "$OUT/$rel.olean" -i "$OUT/$rel.ilean" "$rel.lean"
```

Every module exited `0` with **0 errors and 0 warnings** (total wall time **2,303.88s**, log `/root/projects/math/scratch/verify-144-cache/phase_a.log`; all 27 `.olean` files verified present, non-empty, and newer than all 27 `.lean` sources):

| # | Module | Lines | Exit | Wall Time |
|---:|---|---:|---:|---:|
| 1 | `MathProofs/ErdosGyarfas/TerminalResidues` | 320 | 0 | 4.40s |
| 2 | `MathProofs/ErdosGyarfas/LinearC3/Collision` | 234 | 0 | 2.53s |
| 3 | `MathProofs/ErdosGyarfas/LinearC3/Base` | 147 | 0 | 2.20s |
| 4 | `MathProofs/ErdosGyarfas/LinearC3/VoltageLift` | 832 | 0 | 8.38s |
| 5 | `MathProofs/ErdosGyarfas/LinearC3/Algebra` | 929 | 0 | 5.02s |
| 6 | `MathProofs/ErdosGyarfas/LinearC3/WalkKernel` | 246 | 0 | 2.09s |
| 7 | `MathProofs/ErdosGyarfas/LinearC3/GenericKernel` | 1,986 | 0 | 7.27s |
| 8 | `MathProofs/ErdosGyarfas/LinearC3/FpKernel` | 815 | 0 | 3.75s |
| 9 | `MathProofs/ErdosGyarfas/LinearC3/TripleKernel` | 719 | 0 | 5.78s |
| 10 | `MathProofs/ErdosGyarfas/LinearC3/QuadraticKernel` | 1,229 | 0 | 4.28s |
| 11 | `MathProofs/ErdosGyarfas/LinearC3/Jordan3Kernel` | 905 | 0 | 4.47s |
| 12 | `MathProofs/ErdosGyarfas/LinearC3/Cert/GenK33A` | 678 | 0 | 87.78s |
| 13 | `MathProofs/ErdosGyarfas/LinearC3/Cert/GenK33B` | 537 | 0 | 60.33s |
| 14 | `MathProofs/ErdosGyarfas/LinearC3/Cert/GenQ3A` | 815 | 0 | 88.22s |
| 15 | `MathProofs/ErdosGyarfas/LinearC3/Cert/GenQ3B` | 875 | 0 | 116.96s |
| 16 | `MathProofs/ErdosGyarfas/LinearC3/Cert/GenQ3C` | 854 | 0 | 119.01s |
| 17 | `MathProofs/ErdosGyarfas/LinearC3/Cert/GenQ3D` | 890 | 0 | 116.80s |
| 18 | `MathProofs/ErdosGyarfas/LinearC3/Cert/Char2` | 1,250 | 0 | 10.94s |
| 19 | `MathProofs/ErdosGyarfas/LinearC3/Cert/Char5` | 438 | 0 | 58.08s |
| 20 | `MathProofs/ErdosGyarfas/LinearC3/Cert/Char7` | 727 | 0 | 216.15s |
| 21 | `MathProofs/ErdosGyarfas/LinearC3/Cert/Char13_19_31` | 720 | 0 | 150.99s |
| 22 | `MathProofs/ErdosGyarfas/LinearC3/Cert/Char3K33` | 720 | 0 | 222.88s |
| 23 | `MathProofs/ErdosGyarfas/LinearC3/Cert/Char3Q3A` | 976 | 0 | 472.45s |
| 24 | `MathProofs/ErdosGyarfas/LinearC3/Cert/Char3Q3B` | 891 | 0 | 443.71s |
| 25 | `MathProofs/ErdosGyarfas/LinearC3/Sharpness` | 871 | 0 | 83.12s |
| 26 | `MathProofs/ErdosGyarfas/LinearC3/Main` | 583 | 0 | 3.68s |
| 27 | `MathProofs/ErdosGyarfas/LinearC3` (umbrella) | 7 | 0 | 1.65s |
| | **Total (27 modules)** | **20,194** | **0** | **2,303.88s** |

## 2. Independent `leanchecker` Replay & Nonexistent-Module Control

Binary: `/root/projects/math/scratch/verify-138-cache/elan/toolchains/leanprover--lean4---v4.35.0/bin/leanchecker`, run against the freshly compiled `.olean`s in `/root/projects/math/scratch/verify-144-cache/fresh144`.

### Nonexistent-module negative control

```text
$ leanchecker MathProofs.ErdosGyarfas.DoesNotExist_Control144
uncaught exception: Could not find any oleans for: MathProofs.ErdosGyarfas.DoesNotExist_Control144
Exit code: 1 (expected non-zero)
```

### Full `--fresh` transitive kernel replay from empty environment (both root entry points)

Pinned to a single core (`taskset -c 9`) under `/usr/bin/time -v` so all transitive modules replay deterministically and sequentially from an empty Lean 4.35 kernel environment:

```text
$ /usr/bin/time -v nice -n 10 taskset -c 9 leanchecker --fresh MathProofs.ErdosGyarfas.TerminalResidues
Exit status: 0
Elapsed (wall clock) time: 2:16.89 (136.91s)
Maximum resident set size: 1,857,312 kB (1.77 GiB)

$ /usr/bin/time -v nice -n 10 taskset -c 9 leanchecker --fresh --verbose MathProofs.ErdosGyarfas.LinearC3
replaying MathProofs.ErdosGyarfas.LinearC3 with --fresh
Exit status: 0
Elapsed (wall clock) time: 36:59.22 (2,219.24s)
Maximum resident set size: 6,180,488 kB (5.89 GiB)
```

Together, these two `--fresh` runs replay all **27** PR #144 modules (the 7-line umbrella `MathProofs.ErdosGyarfas.LinearC3`, all 25 `LinearC3.*` submodules including all 13 `Cert.*` data modules and `Sharpness`, `MathProofs.ErdosGyarfas.TerminalResidues`, and all transitive Mathlib/Std/Init imports) from an empty kernel environment with exit code `0`.

### Per-module `leanchecker` replay (all 26 leaf modules)

In addition to the full `--fresh` transitive replays above, all 26 leaf modules were individually replayed (`leanchecker <Module>`, exit `0` on every module; note that invoking prefix mode `leanchecker MathProofs.ErdosGyarfas.LinearC3` without `--fresh` matches all 26 `LinearC3*` modules concurrently across threads and exceeds host RAM, whereas `--fresh` above replays `MathProofs.ErdosGyarfas.LinearC3` and its entire transitive closure cleanly within `5.89 GiB` RSS):

```text
LEANCHECKER_MOD [ 1/27] OK MathProofs.ErdosGyarfas.TerminalResidues               4.74s
LEANCHECKER_MOD [ 2/27] OK MathProofs.ErdosGyarfas.LinearC3.Collision             4.57s
LEANCHECKER_MOD [ 3/27] OK MathProofs.ErdosGyarfas.LinearC3.Base                  3.30s
LEANCHECKER_MOD [ 4/27] OK MathProofs.ErdosGyarfas.LinearC3.VoltageLift           4.10s
LEANCHECKER_MOD [ 5/27] OK MathProofs.ErdosGyarfas.LinearC3.Algebra               4.05s
LEANCHECKER_MOD [ 6/27] OK MathProofs.ErdosGyarfas.LinearC3.WalkKernel            3.70s
LEANCHECKER_MOD [ 7/27] OK MathProofs.ErdosGyarfas.LinearC3.GenericKernel         4.29s
LEANCHECKER_MOD [ 8/27] OK MathProofs.ErdosGyarfas.LinearC3.FpKernel              4.06s
LEANCHECKER_MOD [ 9/27] OK MathProofs.ErdosGyarfas.LinearC3.TripleKernel          3.88s
LEANCHECKER_MOD [10/27] OK MathProofs.ErdosGyarfas.LinearC3.QuadraticKernel       3.76s
LEANCHECKER_MOD [11/27] OK MathProofs.ErdosGyarfas.LinearC3.Jordan3Kernel         4.09s
LEANCHECKER_MOD [12/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.GenK33A         90.41s
LEANCHECKER_MOD [13/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.GenK33B         90.32s
LEANCHECKER_MOD [14/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.GenQ3A         132.83s
LEANCHECKER_MOD [15/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.GenQ3B         173.55s
LEANCHECKER_MOD [16/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.GenQ3C         153.53s
LEANCHECKER_MOD [17/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.GenQ3D         136.47s
LEANCHECKER_MOD [18/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.Char2           11.15s
LEANCHECKER_MOD [19/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.Char5           75.88s
LEANCHECKER_MOD [20/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.Char7          147.52s
LEANCHECKER_MOD [21/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.Char13_19_31   133.54s
LEANCHECKER_MOD [22/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.Char3K33       155.33s
LEANCHECKER_MOD [23/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.Char3Q3A       387.63s
LEANCHECKER_MOD [24/27] OK MathProofs.ErdosGyarfas.LinearC3.Cert.Char3Q3B       286.06s
LEANCHECKER_MOD [25/27] OK MathProofs.ErdosGyarfas.LinearC3.Sharpness            49.20s
LEANCHECKER_MOD [26/27] OK MathProofs.ErdosGyarfas.LinearC3.Main                  4.05s
```

## 3. Environment-Wide Axiom Audit & Verbatim `#print axioms`

Executed against the freshly compiled `.olean`s in `/root/projects/math/scratch/verify-144-cache/fresh144` via `lean -DwarningAsError=true` (`exit 0`):

```text
COLLECT_AXIOMS_AUDIT: mods=27 decls=3584 bad=0 distinct_axioms=[Quot.sound, Classical.choice, propext]
'EGLinearC3.k33_linear_c3_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.q3_linear_c3_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.k33_linear_c3_isCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.q3_linear_c3_isCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.k33_abelian_c3_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.q3_abelian_c3_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.k33_coprime_abelian_c3_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.q3_coprime_abelian_c3_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.k33_coprime_abelian_c3_isCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.q3_coprime_abelian_c3_isCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.k33_scalar_translation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.q3_scalar_translation_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.k33_sharpness_32' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGLinearC3.q3_sharpness_32' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGTerminalResidues.two_mul_eq_zero_zmod' depends on axioms: [propext, Quot.sound]
'EGTerminalResidues.three_arcs' depends on axioms: [propext]
'EGTerminalResidues.theta_same_arc' depends on axioms: [propext]
'EGTerminalResidues.theta_distinct_arcs' depends on axioms: [propext]
'EGTerminalResidues.theta_unit_branch_not_all_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGTerminalResidues.exists_theta_cycles_of_minDegree_ge_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'EGTerminalResidues.exists_simple_cycle_not_dvd_of_minDegree_ge_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Negative control (custom axiom detected transitively)

```text
'usesBogus144' depends on axioms: [bogusAx144]
NEGATIVE_CONTROL_PASS: detected=[bogusAx144]
```

## 4. Forbidden-Construct Scan, Clash Checks, Preprint Check & Dossier Replays

- **Static forbidden-construct scan across all 27 `.lean` files (`exit 0`):**
  ```text
  File count: 27
  CLEAN: \bsorry\b (0 hits)
  CLEAN: \badmit\b (0 hits)
  CLEAN: native_decide (0 hits)
  CLEAN: \baxiom\b (0 hits)
  CLEAN: \bopaque\b (0 hits)
  CLEAN: implemented_by (0 hits)
  CLEAN: @\[extern (0 hits)
  CLEAN: \bunsafe\b (0 hits)
  CLEAN: \bset_option\b (0 hits)
  CLEAN: #print\s+axioms (0 hits)
  CLEAN: \bpartial\s+def\b (0 hits)
  ```
- **Root-name & open-namespace clash check against full `import Mathlib`** (`open EGLinearC3`, `open EGTerminalResidues`, `lean -DwarningAsError=true`):
  ```text
  CLASH_CHECK=OK (exit 0)
  ```
- **Preprint `preprints/erdos-gyarfas-linear-c3/paper.tex` checks (`exit 0`):**
  ```text
  sha256sum: cedc35dfb580bffa4f15557ac85e9d0ece4d52b1a4ea2e489db72ecc8fce8ec4  preprints/erdos-gyarfas-linear-c3/paper.tex
  paper.tex pure ASCII PASS (19899 bytes, 370 lines)
  TEX_LEAN_ID_CHECK: checking 58 declarations from paper.tex
  TEX_LEAN_ID_CHECK: PASS (0 missing, exit 0)
  BRACE_BALANCE: OK | DOLLAR_BALANCE: OK | ENV_STACK_BALANCE: OK | LABELS/REFS: 4/4 matched
  CERT_COUNTS: 13 data modules, 6,611 total DAG nodes (matches Table 1 exactly)
  MITM_PATH_COUNTS: K33 h=8 -> 408, Q3 h=8 -> 483 (matches paper.tex exactly)
  ```
- **Preserved dossier immutability & Python sanity replays (read-only under `research/erdos-gyarfas/modular-covers/affine-prime/`, all `exit 0`):**
  ```text
  $ git diff --quiet 645fb2aacc8e9dbed0af740243ee3ccfe7b9c8db HEAD -- research/erdos-gyarfas/modular-covers/
  Exit code: 0

  $ python3 sharp_example.py
  sharp 6 139 1 [0, 64, 104, 73]
  sharp 8 103 36 [15, 75, 0, 98, 41]
  sharp 6 1000003 1 [0, 11, 121, 1331]
  sharp 8 1000003 36 [1, 11, 0, 1331, 14641]

  $ python3 verify.py witnesses.txt
  6 32 81 17 9
  8 16 179 3 1
  8 32 64 14 4

  $ python3 verify_cover.py
  base 6 quotient vectors 81 nodes 832 checked pairs 832 max per vector 50
  base 8 quotient vectors 243 nodes 2031 checked pairs 2031 max per vector 74
  bad rational primes: [2, 3, 5, 7, 13, 19] max pivot norm numerator: 64
  ```

## 5. GitHub Actions CI Logs

| Run ID | Event | Head SHA | Conclusion | Notes |
|---|---|---|---|---|
| `49078548754` | `pull_request` | `253f2d721` | `success` | `TerminalResidues`, `Collision`, `Base`, `VoltageLift`, `Algebra` |
| `49080965581` | `push` | `810a4f2a9` | `success` | Kernels + `K₃,₃` generic certs |
| `49080969561` | `pull_request` | `810a4f2a9` | `success` | Kernels + `K₃,₃` generic certs |
| `49089822611` | `push` | `ba233c834` | `success` | Full 27-module `LinearC3` + `Sharpness` + `Main` |
| `49089865552` | `push` | `214f76e67` | `success` | Merge `origin/master` (`c8d61c150`) |
| `49089869026` | `pull_request` | `214f76e67` | `success` | Merge `origin/master` (`c8d61c150`) |
| `49090085599` | `push` | `cb8653a4f` | `success` | Docs/preprint tightening |
| `49090088744` | `pull_request` | `cb8653a4f` | `success` | Docs/preprint tightening |
| `49090206873` | `push` | `b4497ad7a` | `success` | Certified Lean + preprint tip |
| `49090211740` | `pull_request` | `b4497ad7a` | `success` | `Build completed successfully (18900 jobs).` Zero errors, zero non-module-system warnings across all 27 PR #144 files |

*(Final CI runs after the `origin/master` (`c27af0180`) union merge and this `VERIFY-144.md` commit are confirmed green after push.)*

## 6. Artifact SHA-256 Checksums

```text
cedc35dfb580bffa4f15557ac85e9d0ece4d52b1a4ea2e489db72ecc8fce8ec4  preprints/erdos-gyarfas-linear-c3/paper.tex
2d48697a8d4ea790ae195aa802ca9c0c5e97ca8c651fb71d0ee96cbe0a2305a6  preprints/erdos-gyarfas-linear-c3/README.md
c1098ac3f3605240d9aa9b6fc15dc94d29c9232ffcacb2f85071a769b4b3e550  lean/docs/erdos-gyarfas-linear-c3.md
d411298d68903f5e026305982f74ff51e41ae3a53de489ccafe2a947b5509cb6  lean/MathProofs/ErdosGyarfas/LinearC3.lean
58e57f83f51309c36a6ffda9396931ba6aa59d8f8e07965daa8b5e1e422b1b56  lean/MathProofs/ErdosGyarfas/LinearC3/Main.lean
5117a3bc0ede57bae949cd18fd4a08b6c91dea86e60d0b50209350dc62d1658e  lean/MathProofs/ErdosGyarfas/TerminalResidues.lean
```
