# Build Report (`STRC6/d5_lemmas/` — Hydrogen Build)

> **Epistemic Status:** **Candidate (`READY FOR VERIFY`)** — Built per [BRIEF_D5LEMBUILD.md](file:///workspace/research/STRC6/BRIEF_D5LEMBUILD.md) and [PLAN.md](file:///workspace/research/STRC6/d5_lemmas/PLAN.md) (`sha256: b48996a5c148960f2dbd6efcab11014f66d7d4433c0bf2b68c2dbd31431e9c2c`). Independent fresh verification (per [PLAN.md §4.2](file:///workspace/research/STRC6/d5_lemmas/PLAN.md#L725-L744)) has not yet run. Scope is strictly the Lean 4 case-split, structural, orientation, and sorting prerequisites for $\Delta = 5, T = 16, C_6$-free graphs; no SAT runs were executed and no $\Delta = 5$ global bound claim is made.

**Status:** **READY FOR VERIFY**

---

## 1. Sequential Build Summary (`PLAN.md §4.1` Check 1 & Check 6)

All four modules in [STRC6/d5_lemmas/](file:///workspace/research/STRC6/d5_lemmas/) were compiled sequentially in dependency order (`BoundsD5` $\to$ `OPathFreeD5` $\to$ `Swap01D5` $\to$ `ProfileSortD5`) via [run_low.sh](file:///workspace/research/STRC6/run_low.sh) `3000` with:
- Lean binary: `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean` (`-j1 -M 3000 -s 65536 -R /workspace/research/STRC6/d5_lemmas`)
- Pinned `LEAN_PATH`: `$(cd /workspace/conjectures/formal-conjectures && lake env printenv LEAN_PATH):/workspace/research/STRC6/l149:/workspace/research/STRC6:/workspace/research/STRC6/d5_lemmas`
- Zero Mathlib/Lake rebuilds; outputs in `d5_lemmas/` are strictly the 4 `.lean` sources, 4 `.olean` files, this report, and `HASHES.sha256`.

| Module | LOC | `rc` | Errors / Warnings | Wall Time (s) | Peak RSS (KB / MB) | `.olean` Size (bytes) |
|---|---:|---:|---|---:|---:|---:|
| [BoundsD5.lean](file:///workspace/research/STRC6/d5_lemmas/BoundsD5.lean) | 218 | 0 | 0 / 0 | 6.592 | 2,080,648 KB (2,031.9 MB) | 2,629,464 |
| [OPathFreeD5.lean](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean) | 1,408 | 0 | 0 / 0 | 12.263 | 2,235,400 KB (2,183.0 MB) | 5,404,528 |
| [Swap01D5.lean](file:///workspace/research/STRC6/d5_lemmas/Swap01D5.lean) | 316 | 0 | 0 / 0 | 2.141 | 1,966,144 KB (1,920.1 MB) | 642,256 |
| [ProfileSortD5.lean](file:///workspace/research/STRC6/d5_lemmas/ProfileSortD5.lean) | 894 | 0 | 0 / 0 | 15.418 | 2,253,600 KB (2,200.8 MB) | 7,305,272 |
| **Total** | **2,836** | **0** | **0 / 0** | **36.414** | **max 2,200.8 MB** (`< 2,500 MB`) | **15,981,520** |

- **Disk Usage:** `du -sh /workspace/research/STRC6/d5_lemmas/` = `16M` (`16,200,386` bytes across the 4 `.lean` + 4 `.olean` + `PLAN.md` + `PLAN.md.sha256`, before adding `BUILD_REPORT.md` and `HASHES.sha256`) — well under the `< 50 MB` cap in [BRIEF_D5LEMBUILD.md](file:///workspace/research/STRC6/BRIEF_D5LEMBUILD.md). *(Note: [PLAN.md §4.1(6)](file:///workspace/research/STRC6/d5_lemmas/PLAN.md#L722) estimated `< 15 MB`; the 4 `.olean` files alone sum to `15,981,520` bytes = `15.24 MiB`, largely due to `ProfileSortD5.olean` at `7.31 MB`.)*
- **Peak RSS:** `2,200.8 MB` max across all 4 builds (well under both the `2,500 MB` `nextwatch` warn threshold and `-M 3000`).

---

## 2. Read-Only Protection Audit (`PLAN.md §4.1` Check 2)

Verified both pre-build and post-build:
- **PLAN.md integrity:** `sha256sum -c PLAN.md.sha256` $\to$ `PLAN.md: OK` (`b48996a5c148960f2dbd6efcab11014f66d7d4433c0bf2b68c2dbd31431e9c2c`).
- **`v2_B4/` parity (`27/27` files):** `grep -oE '[0-9a-f]{64}  \./.*' HASHES.md | sha256sum -c - --strict` in `STRC6/v2_B4/` passed `OK` for every file listed in [v2_B4/HASHES.md](file:///workspace/research/STRC6/v2_B4/HASHES.md).
- **`STRC6/` and `STRC6/l149/` parity:** All shared `.lean` files in `STRC6/` and `STRC6/l149/` matched `v2_B4/HASHES.md` byte-for-byte (`CNFC6.lean`, `CasesC6.lean`, `CutsD4.lean`, `HkBridge.lean`, `HkDisproof.lean`, `ReductionC6.lean`, `SoundnessC6.lean`, `l149/{CNF,Lemmas6,Reduction,Reduction6,Soundness}.lean`), and `l149/CNF6.lean` matched [NOTES.md:173](file:///workspace/research/STRC6/NOTES.md#L173) (`1c2a2197e56a48eaf4934c0331ed2f9a445d2f048bfe28ce1803c35d012afbc4`).
- **Filesystem audit (`find /workspace/research/STRC6 -newer PLAN.md.sha256`):** Zero modified or newly created files outside `STRC6/d5_lemmas/` (aside from `STRC6/run_low.log` appended by `run_low.sh`). `TIERCcheck/` and `W=29` were untouched.

---

## 3. Axiom & Static Hygiene Gate (`PLAN.md §4.1` Check 3)

Static regex scan across `/workspace/research/STRC6/d5_lemmas/*.lean`:
```
grep -rnE '\b(sorry|admit|native_decide|unsafe|partial|implemented_by|extern|csimp)\b|axiom |import Mathlib\.Tactic|#eval' /workspace/research/STRC6/d5_lemmas/*.lean
```
Result: **0 matches** (`CLEAN_HYGIENE`).

Verbatim `#print axioms` output emitted during clean compilation of each module (all strictly `⊆ {propext, Classical.choice, Quot.sound}`):

### `BoundsD5.lean`
```
'Erdos149.reduced_regular_at_two_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.reduced_even_of_odd_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.mem_casesD5_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.lemma4_bounds_5_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.lemma4_bounds_5_16_w6' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `OPathFreeD5.lean`
```
'Erdos149.c6free_O_edge_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.c6free_O_P3_unique_nbr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.no_P3_in_O_of_c6Free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.c6free_no_P3_in_O_d5_rge8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.c6free_deg_O_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.c6free_O_bounds_d5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.c6free_O_bounds_d5_c6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.casesD5C6_length' does not depend on any axioms
'Erdos149.mem_casesD5C6_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.casesD5C6_subset_casesD5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.lemma4_bounds_5_16_c6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.lemma4_bounds_5_16_c6_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Swap01D5.lean`
```
'Erdos149.swap01Witness_n'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.swap01Witness_r₀' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.swap01Witness_deg0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.swap01Witness_deg1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.swap01Witness_k11_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.swap01Witness_c6Free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.orientAnchorDeg_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.orientAnchorDeg_c6Free' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `ProfileSortD5.lean`
```
'Erdos149.profiles5_lengths' does not depend on any axioms
'Erdos149.profiles5Ordered_lengths' does not depend on any axioms
'Erdos149.profiles5_r10_eq' does not depend on any axioms
'Erdos149.mem_profiles5_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.mem_profiles5Ordered_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.ProfileStage1Witness.deg0_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.ProfileStage1Witness.deg1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.ProfileStage1Witness.k11_eq_k11_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.ProfileSortedWitness.k11_eq_k11_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.sort_stage1_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.sort_stage3_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.c6free_d5_reduce_and_sort_unordered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.c6free_d5_reduce_and_sort_72_unordered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.c6free_d5_reduce_and_sort_ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos149.c6free_d5_base_cnfGen_sat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Exact Statement Fidelity & Existing-Chain Plug-In Checks (`PLAN.md §4.1` Checks 4–5)

A scratch Lean test (`/tmp/test_d5_lemmas.lean`, deleted immediately after passing) importing `ProfileSortD5` was compiled via `run_low.sh 3000` (`lean -j1 -M 3000 -s 65536`), passing with `rc = 0` (`TEST_D5_OK`) and checking:
1. **Verbatim signature equality** against [PLAN.md §1.2](file:///workspace/research/STRC6/d5_lemmas/PLAN.md#L32-L469) via explicit `example` type annotations for every exported theorem and lemma across `BoundsD5`, `OPathFreeD5`, `Swap01D5`, and `ProfileSortD5`.
2. **Concrete list & boundary membership checks (`rfl` / `decide`):**
   - `casesD5.length = 72`, `casesD5C6.length = 59`
   - `(18, 9) ∈ casesD5`, `(18, 9) ∉ casesD5C6`, `(21, 8) ∉ casesD5C6`, `(18, 10) ∉ casesD5C6`
   - `(13, 5), (18, 6), (21, 7), (20, 8), (16, 9), (16, 10) ∈ casesD5C6`
   - `profiles5 5 = [(0,2,1), (0,3,0), (1,1,1), (1,2,0), (2,1,0), (3,0,0)]` (`rfl`), `(profiles5 6).length = 9`, `(profiles5 7).length = 6`, `(profiles5 8).length = 4`, `(profiles5 9).length = 2`, `profiles5 10 = [(0,4,4)]` (`rfl`)
   - `(0, 4, 3) ∈ profiles5 9`, `(1, 3, 3) ∈ profiles5 9`, `(0, 3, 4) ∉ profiles5 9`, `(0, 3, 4) ∈ profiles5Ordered 9`
3. **Live `Soundness.lean` plug-in:** `c6free_d5_base_cnfGen_sat` elaborates sorry-free against `l149/Soundness.olean`'s `sorted_witness_sat_cnfGen_base` using `ProfileSortedWitness.toSortedWitness`.
4. **No `ReducedWitness6.hseed_orient` conflict:** `Swap01D5.lean` and `ProfileSortD5.lean` operate strictly on `ReducedWitness` after `strong_clique_reduction6_c6`, with zero references to `hseed_orient` and `l149/Reduction6.lean` untouched.

---

## 5. Frozen SHA-256 Checksums (`PLAN.md §4.1` Check 7)

Also recorded for all newly created files in [HASHES.sha256](file:///workspace/research/STRC6/d5_lemmas/HASHES.sha256):

| File | `sha256sum` |
|---|---|
| [BoundsD5.lean](file:///workspace/research/STRC6/d5_lemmas/BoundsD5.lean) | `2d8d2aead7cfa744b1f4fda6aa824e5c25b905e29a0f5919a133c4bebfc36516` |
| `BoundsD5.olean` | `798a8b411537cb8856f0a6a8e2e31b17bd07f9554a2cd52789c930d026973b31` |
| [OPathFreeD5.lean](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean) | `db9764cde6d6b0f95aa52b3a81ca2857a0fdb6126cb11895be9cc985fcf92207` |
| `OPathFreeD5.olean` | `d9ccf3c109d6b02ca96c7bf04a0f69cb2f59bb2f472d149c41c5ff343c1ec4` |
| [Swap01D5.lean](file:///workspace/research/STRC6/d5_lemmas/Swap01D5.lean) | `39fe58b4cd91399f1bae0014854d785b1c169d8b5e3c0b9cd6b8c9167d66340c` |
| `Swap01D5.olean` | `d78cac3af3fe7b763a671d822588aad0bfdabc764b101ced65188a4fb80146d7a` |
| [ProfileSortD5.lean](file:///workspace/research/STRC6/d5_lemmas/ProfileSortD5.lean) | `92d10a7e6dd1a48edcd0d0643a080559162a4af5834a62e9d3a436ce9ffd4ff9` |
| `ProfileSortD5.olean` | `3b5d68551520f3efeebac109a3673c422da8d403aecbe3fec25bd1769e3fa688` |
