# D6 SAT + Lean Certification Build Report (`STRC6/d6sat/BUILD_REPORT.md`)

- **Problem:** $C_6$-free graphs with maximum degree $\Delta(G) \le 6$, line-graph clique number ($\omega'_2(G) \le 20$, refuting $T = 21$; sharp via 15-vertex hairy $K_5$ $H_{3,6}$ with $|C| = 20$).
- **Lean Toolchain:** `leanprover/lean4:v4.33.1` (`/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean`).
- **Cold Audit Runtime:** `362.55s`, `82/82` modules built cold cleanly (`max VmHWM=931 MB <= 1000 MB`), `0` `OVER_1GB` entries across `3,682` `BUILD_PROGRESS.md` lines.
- **Workspace Footprint:** `2.6M` (`/workspace/research/STRC6/d6sat`), `0` `.cnf`/`.lrat`/`.lrat.xz`/`.olean`/`.ir` files in workspace (`/tmp/D6SAT` = `335M`, `/tmp/D6PILOT` = `18M`, `/tmp/D6AUDIT` removed).

## 1. Gate & Pipeline Summary

| Stage | Key Observed Outcome | Peak Memory / Size | Artifact |
|---|---|---:|---|
| **Gate 0A** | Lean `v4.33.1` `module` + `--setup` `ProbeA`/`ProbeB` compiled (`rc=0`) | `881 MB VmHWM` | `BUILD_PROGRESS.md` |
| **Gate 0B** | Pilot `5/5` SAT `verify_witness=True`; `13/13` UNSAT `cake_rc=0` `s VERIFIED UNSAT` | `195.98 MB` `cake_lpr` RSS | `PILOT_REPORT.md` |
| **Phase 1B (CEGAR)** | `392` Stage 3b+ leaves (`73` cells), `392/392` UNSAT (`0` SAT), `20041` raw / `11885` pruned cuts across `55` leaves (`9` leaves `> 400` cuts, max `714` on `n16_r7_p0_5_0_t2m`), wall `130.36s` | — | `/tmp/D6SAT/p1/leaf_cache.json` |
| **Phase 1D (Lean Emit)** | `392/392` plain `#eval` CNFs (`36` shards `EmitC6_D6_s01..s36.lean`), `392/392` SHA-256 identical to `d6_serializer.py`, `392/392` DIMACS audited, total `123455177` bytes (`117.74 MiB`), wall `51.89s` | `471 MB VmHWM` | `/tmp/D6SAT/p1/lean_cnf_manifest.json` |
| **Phase 2 (LRAT + Cake)** | `392/392` `cadical` (`rc=20`) + `cake_lpr_safe` (`rc=0`, `s VERIFIED UNSAT`), max raw LRAT `2.527 MiB`, total `.lrat.xz` `56.93 MiB`, wall `105.36s` | `cad 23.55 MB` / `cake 195.99 MB` | `LRAT_MANIFEST.tsv` |
| **Phase 3 (Re-encode)** | Independent Binary Totalizer + suffix-SB2: `5/5` SAT controls OK, `3/3` mirror UNSAT, `392/392` leaves `s VERIFIED UNSAT`, wall `146.49s` | `211.93 MB` `cake_lpr` RSS | `/tmp/D6SAT/reenc/phase3_summary.json` |
| **Phase 4 (Cold Audit)** | Hygiene `118/118` clean, `82/82` cold rebuild (`82/82` `.olean` SHA-256 live==cold), `392/392` cold emit byte-identical (`471 MB VmHWM`), `392/392` `.lrat.xz` replay `s VERIFIED UNSAT`, `10/10` tamper rejections | `931 MB VmHWM` / `195.85 MB` replay RSS | `HASHES.sha256`, `OLEAN_HASHES_build.sha256` |

## 2. Verbatim `#print axioms` and Elaborated Headline Statements

Executed via `CheckAxioms.lean` against fresh cold-built `/tmp/D6AUDIT/olean` (`rc=0`, `wall=0.88s`, `VmHWM=769MB`, `smaps Rss=772MB`, `need=700`):

```text
'D6.c6free_strong_clique_bound_deg6_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound]
'D6.hairyK5_d6_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'D6.c6free_strong_clique_deg6_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'D6.c6free_6_21_implies_cases_sat' depends on axioms: [propext, Classical.choice, Quot.sound]
'D6.cnfD6_sat_of_sorted' depends on axioms: [propext, Classical.choice, Quot.sound]
'D6.reduced_T_le_cpairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'D6.lightBaseCNF_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'D6.r12LightBaseCNF_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'D6.leavesD6List_covered' depends on axioms: [propext, Classical.choice, Quot.sound]
'D6.cnfD6List_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'D6.leavesD6List_length' depends on axioms: [propext]
'D6.leavesD6Id_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
D6.c6free_strong_clique_bound_deg6_mathlib : (∀ leaf ∈ D6.leavesD6List,
    ∀ (σ : ℕ → Bool), D6.evalCNF σ (D6.cnfD6 leaf) = false) →
  ∀ {N : ℕ} (G : SimpleGraph (Fin N)) [inst : DecidableRel G.Adj],
    G.maxDegree ≤ 6 →
      (¬∃ u p, p.IsCycle ∧ p.length = 6) →
        ∀ (C : Finset (Sym2 (Fin N))),
          (∀ e ∈ C, e ∈ G.edgeSet) →
            (∀ e₁ ∈ C,
                ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
              C.card ≤ 20
D6.hairyK5_d6_sharpness : ∃ G x C,
  G.maxDegree ≤ 6 ∧
    (¬∃ u p, p.IsCycle ∧ p.length = 6) ∧
      C.card = 20 ∧
        (∀ e ∈ C, e ∈ G.edgeSet) ∧
          ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2
D6.c6free_strong_clique_deg6_conditional : (∀ leaf ∈ D6.leavesD6List,
    ∀ (σ : ℕ → Bool), D6.evalCNF σ (D6.cnfD6 leaf) = false) →
  ∀ {N : ℕ} (G : SimpleGraph (Fin N)),
    D6.MaxDegreeLe G 6 → ∀ (C : Finset (Sym2 (Fin N))), D6.IsStrongClique G C 21 → D6.C6Free G → False
```

- Zero `sorryAx` and zero `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies on any headline, sharpness, bridge, or coverage theorem.

## 3. Hygiene Check Output

1. `run_p4_audit.py::check_hygiene()` (comment-stripped scan across `/workspace/research/STRC6/d6sat/src/D6`):
   - `{'lean_files_checked': 118, 'hits': [], 'eval_files_count': 36}`
2. Independent raw `grep` verification across `/workspace/research/STRC6/d6sat/src/D6`:
   ```text
   $ grep -rnE "\b(sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|unsafe)\b|^\s*set_option\b|^\s*(private\s+)?opaque\b" /workspace/research/STRC6/d6sat/src/D6
   (rc=1, 0 matches across all 118 .lean files)

   $ grep -rn '#eval' /workspace/research/STRC6/d6sat/src/D6
   37 total matches: 36 emitter scripts D6/EmitC6_D6_s01.lean..EmitC6_D6_s36.lean + 1 docstring comment in D6/EmitCore_D6.lean:8
   ```

## 4. Per-Module Cold Build Metrics & `.olean` SHA-256 (`82/82`)

All `82` modules below built cold into `/tmp/D6AUDIT/olean` (`rc=0` for every module, total compile wall time `181.21s`). Every SHA-256 matches the live `/tmp/D6SAT/olean` build bit-for-bit (`82/82 live==cold` in `OLEAN_HASHES_build.sha256`). *Note:* Modules marked `0 MB` (`38–58 MB`) by `vmhwm_watch.py` completed within ~`0.34–0.36s` between `0.25s` polling ticks; passive `0.10s` `smaps_rollup` RSS is shown alongside for every module.

| # | Module | rc | Wall | `VmHWM` | Anon+Shmem | `smaps` Rss / Anon | `.olean` SHA-256 (live = cold) |
|---:|---|---:|---:|---:|---:|---:|---|
| 1 | `D6.CNFCore_D6` | 0 | 4.304s | 324 MB | 121 MB | 322 / 119 MB | `b670b4bc473c790f58cde7b02d131917cd393cb486bb071a6c1488820adbcc1c` |
| 2 | `D6.CNFSemantics_D6` | 0 | 4.525s | 329 MB | 127 MB | 350 / 150 MB | `3ce9323f3258edf966d6eebf92fd1f0cdc5567d1a321dd2e8c93c468cdd73481` |
| 3 | `D6.Core.Reduction` | 0 | 8.368s | 899 MB | 232 MB | 898 / 239 MB | `92ac106878347f950e9f4c974b672a0dfaf5290e624375104136346b13c53256` |
| 4 | `D6.Core.Budget_A` | 0 | 2.123s | 845 MB | 140 MB | 846 / 141 MB | `d7fc6063042e1cbf9aeaf96caf3330aa567b5750708d6e72747a2e17c74c772e` |
| 5 | `D6.Core.Budget_B` | 0 | 4.443s | 893 MB | 183 MB | 900 / 191 MB | `764e331a1d5bd7bfbeab34245e0482b5e9f2e632f88eaf5d738ff52097a9b3bf` |
| 6 | `D6.Core.SortedWitness` | 0 | 9.178s | 898 MB | 244 MB | 921 / 267 MB | `9ee2a9c05417ea7be175536185b63c665f96b9fe7af44acd40aa32d30a197f7b` |
| 7 | `D6.Core.OPathFree` | 0 | 4.744s | 814 MB | 163 MB | 830 / 180 MB | `0fbe06ded0f251369ebaa1b7dc0568fc9dd9059d6654548c6cc238ff0cf6111d` |
| 8 | `D6.Core.Swap01` | 0 | 1.904s | 783 MB | 137 MB | 785 / 139 MB | `573dbc759076b87944dcd04ec7e8c6d779161bedef2dddb9d35799a573ef3a90` |
| 9 | `D6.BoundsD6` | 0 | 4.265s | 833 MB | 183 MB | 848 / 202 MB | `96627fe305cf24884d1182d1708a676206438fbb5ce46de749f2bcabbae6beb2` |
| 10 | `D6.ProfileSortD6_Defs` | 0 | 6.142s | 906 MB | 250 MB | 901 / 253 MB | `fd188249fed6ee882e27c819927e23426943ce92929e526ff443a81df7ada007` |
| 11 | `D6.ProfileSortD6_Stage1` | 0 | 7.996s | 845 MB | 187 MB | 858 / 208 MB | `30244f551f3d67f085ea7aa2ae49c06ba1d4004744c73dda4960a31a7386b87c` |
| 12 | `D6.ProfileSortD6_Stage3` | 0 | 2.725s | 804 MB | 154 MB | 813 / 165 MB | `24fbf12ce9fbcae13528e2a80769d9e415b63e227df3d2d5e3f50061c1dcb89e` |
| 13 | `D6.E2Helpers_D6` | 0 | 5.451s | 850 MB | 198 MB | 865 / 213 MB | `05d7864c6b711df4f218505ef979027ef583c38898b2b490e05a097651a239bc` |
| 14 | `D6.E2Bounds_r10_12` | 0 | 9.73s | 923 MB | 276 MB | 940 / 292 MB | `3d6e73bf03a458e0d9579e8702b5b778557e0205fd2326dc517b33d0085a6c1f` |
| 15 | `D6.E2Bounds_r9_A` | 0 | 8.212s | 931 MB | 275 MB | 923 / 276 MB | `a7d07b56c8b3305cbfcc7d3f275e9f0a0d6ae1d63a6bf8635f107450cbc3b2bf` |
| 16 | `D6.E2Bounds_r9_B` | 0 | 4.448s | 824 MB | 175 MB | 839 / 192 MB | `0a5ecc50be9c81973e92d6c70e41a89d92d373eeb7690cfa7ff5cdec5b4521f6` |
| 17 | `D6.E2Bounds_r9_043` | 0 | 6.329s | 856 MB | 206 MB | 872 / 224 MB | `f1e10985b4318b4c17cf7178d9f9f2595c9097044492730eab284ce8b021401d` |
| 18 | `D6.E2Bounds_D6` | 0 | 5.765s | 916 MB | 266 MB | 914 / 264 MB | `8e21c79415bd65358730dbef5ae2620a006596992127f2da5dba5f7b987e18da` |
| 19 | `D6.ReduceD6` | 0 | 1.579s | 787 MB | 141 MB | 787 / 143 MB | `5e0ec5eb4565b55a3ab46aac7fdfcda78638ce1f295d13d303cb686fffc1d198` |
| 20 | `D6.BridgeD6_Clauses` | 0 | 3.425s | 809 MB | 161 MB | 809 / 163 MB | `5f2b8fc3cba035d88550bfb671b2d096b8e7d3565038c923ef0c238762b1321f` |
| 21 | `D6.BridgeD6_Main` | 0 | 1.941s | 798 MB | 145 MB | 797 / 146 MB | `519cf652a7d43334d638fc829b4411a08c789db875965d2744022f1d572184b9` |
| 22 | `D6.HairyK5_D6_Core` | 0 | 1.837s | 796 MB | 138 MB | 786 / 137 MB | `44bb62c53f446bbaa32f0ce2bae97fda284136907f798de852fd0b2dbf86fc18` |
| 23 | `D6.EmitCore_D6` | 0 | 0.345s | 38 MB | 6 MB | 245 / 47 MB | `9277c05d5475b506f8144f14d94afc9415c20004f35c2f0f14ea25f05e5e7f43` |
| 24 | `D6.LeafParamsD6` | 0 | 1.478s | 267 MB | 66 MB | 267 / 66 MB | `5eabfe01b8f2735c5528c544467949743c014074279aa48f97e1ed56fa1ccef9` |
| 25 | `D6.CutsD6_s01` | 0 | 0.823s | 264 MB | 61 MB | 259 / 61 MB | `417538e4dfd8509d8a894f7eaf432d42abb7ffff16b1ce05fe1751f64a39a640` |
| 26 | `D6.CutsD6_s02` | 0 | 1.381s | 274 MB | 77 MB | 279 / 82 MB | `cc8e67d2491da5529a270ca344e2f7bf12eace5b64c1681306cceeb7240bc1a8` |
| 27 | `D6.CutsD6_s03_p1` | 0 | 1.642s | 286 MB | 90 MB | 286 / 90 MB | `3cb94c5c116923fe70e7cc6f0a1536e7c1262825cf6fa3aeaccf4d08bf9a2e72` |
| 28 | `D6.CutsD6_s03_p2` | 0 | 1.106s | 268 MB | 73 MB | 289 / 93 MB | `beb575b506f11a1970d65fb0432540e8f20f923320a718d9290bf655481fe2e2` |
| 29 | `D6.CutsD6_s03` | 0 | 0.356s | 214 MB | 27 MB | 242 / 45 MB | `93319f8df4d22353b75a0a88373df9e98222679e84f817129f351bdc1777ecd7` |
| 30 | `D6.CutsD6_s04` | 0 | 1.258s | 285 MB | 88 MB | 272 / 75 MB | `a0254fc0d21800d81ca00371eaa10d0ac9a70f3de785cbedceab16f6978634ad` |
| 31 | `D6.CutsD6_s05` | 0 | 1.372s | 276 MB | 79 MB | 299 / 102 MB | `a0f9ac4491dc691675ca402263d36a22483d4b5054cb1d82dff19e2f9dc3e1a6` |
| 32 | `D6.CutsD6_s06` | 0 | 0.926s | 259 MB | 63 MB | 264 / 67 MB | `f984a908fd1eb98d4e0e5ebd2c5444e6a57b43388ec48894008f66947e387454` |
| 33 | `D6.CutsD6_s07_p1` | 0 | 1.573s | 286 MB | 89 MB | 299 / 103 MB | `798dd0b9af0fa1664655c88b239cce930343d35206fbb1e3c2b173fd1e6c812a` |
| 34 | `D6.CutsD6_s07_p2` | 0 | 0.35s | 175 MB | 19 MB | 220 / 32 MB | `ac351360a0cb03325741739135dfc7ac296b173786f430db36492c7543278439` |
| 35 | `D6.CutsD6_s07` | 0 | 0.346s | 58 MB | 9 MB | 218 / 30 MB | `559c9d354157b699484c3197f5ecec08c92f9668620f19f86e4a14795011c1fe` |
| 36 | `D6.CutsD6_s08` | 0 | 0.343s | 0 MB | 0 MB | 226 / 36 MB | `5910f121fc2ba3917ec7b95d60604fbb9334fd14454354261720c36e58e2c6be` |
| 37 | `D6.CutsD6_s09_p1` | 0 | 1.41s | 282 MB | 86 MB | 284 / 88 MB | `f04f9311eea6442ba3d6cceffb4d293a46e325d98dc568d2fdb8164788f14f95` |
| 38 | `D6.CutsD6_s09_p2` | 0 | 0.449s | 246 MB | 49 MB | 242 / 48 MB | `3e5678166301b195ba1c2987ae72601c817c74299931f3d901c458836d5745c4` |
| 39 | `D6.CutsD6_s09` | 0 | 0.348s | 0 MB | 0 MB | 217 / 29 MB | `9b89620706a60f7a8852fb7d2d60ab88cfc331a68aad4790fddc4c99427c163a` |
| 40 | `D6.CutsD6_s10` | 0 | 0.992s | 276 MB | 79 MB | 275 / 78 MB | `e0987bd0b6d512f40b0380f6b934b034f9306d56ab9c2142ca244fc2e0f87c48` |
| 41 | `D6.CutsD6_s11` | 0 | 0.879s | 257 MB | 61 MB | 262 / 64 MB | `c86a53ac7eb2bfc518b7cb2f013cd9429570a1b0788b3e3f4ba40d1daecd9792` |
| 42 | `D6.CutsD6_s12_p1` | 0 | 1.61s | 286 MB | 90 MB | 295 / 99 MB | `d425975f6be5005da1d6130de04f874502b3dc142ded166a47d785d4bf968640` |
| 43 | `D6.CutsD6_s12_p2` | 0 | 0.665s | 245 MB | 51 MB | 252 / 56 MB | `aebde75d9df42cb96d0f236c74b4e9119f3a9280ff9f0a09b5bfc264013348b4` |
| 44 | `D6.CutsD6_s12` | 0 | 0.348s | 134 MB | 13 MB | 224 / 34 MB | `68ff31d8b7d39fd6bf058897af7f83e99d7d1390c5cfabad3b92ff11f8ffaa7c` |
| 45 | `D6.CutsD6_s13` | 0 | 0.346s | 243 MB | 45 MB | 218 / 30 MB | `9cafb611c95176fc3c6f9f46ef856622b184e193db34c70c58cc973b5540cd75` |
| 46 | `D6.CutsD6_s14_p1` | 0 | 1.35s | 284 MB | 88 MB | 301 / 105 MB | `6811d2bfdadfb7b81498d424a2d38b0e11813cb153821beca8d0e71d077f0905` |
| 47 | `D6.CutsD6_s14_p2` | 0 | 1.041s | 268 MB | 72 MB | 274 / 78 MB | `c07f805a2dd48583c6bd150623d278ffea50b5b1969d7f7b67fdc9b57b96eaac` |
| 48 | `D6.CutsD6_s14` | 0 | 0.354s | 118 MB | 13 MB | 242 / 44 MB | `73e6d4f902c3b89fd1d8b1742ee5e304d781bd0c4058b4a7362157500c4085bd` |
| 49 | `D6.CutsD6_s15` | 0 | 1.305s | 276 MB | 80 MB | 280 / 83 MB | `62c83ba1767727dae7d570514295e47daca4598caca54ee851598a01d1b6e420` |
| 50 | `D6.CutsD6_s16` | 0 | 1.309s | 270 MB | 73 MB | 280 / 83 MB | `4e01c6754adf1c98af5862530a53abff72937e206331f96d24e54a30206f20c8` |
| 51 | `D6.CutsD6_s17_p1` | 0 | 1.415s | 275 MB | 79 MB | 298 / 102 MB | `984480c69986b93f8e0f01b8f13825b23f4a45f419c3d38745f902a0bff23545` |
| 52 | `D6.CutsD6_s17_p2` | 0 | 0.431s | 241 MB | 45 MB | 241 / 47 MB | `fbf5320bcfe7330c257d0a2c6a60c674c7501c85bb022a7b525c4efed9ed8eb5` |
| 53 | `D6.CutsD6_s17` | 0 | 0.36s | 203 MB | 24 MB | 249 / 52 MB | `5c0e6a7bfb147cd8478c1cd8deb901987cf71d71684ac0e66a00f1d12549ec75` |
| 54 | `D6.CutsD6_s18` | 0 | 0.617s | 245 MB | 51 MB | 253 / 56 MB | `399f0909bfbabcd98be3cc5e547fc3004a06fa3f78a2135cbf7b9e2018dd02db` |
| 55 | `D6.CutsD6_s19_p1` | 0 | 1.694s | 280 MB | 84 MB | 305 / 109 MB | `f869482bb8c35c46442362cce65d44445e0a37995ce481029f95221d3cef9aa4` |
| 56 | `D6.CutsD6_s19_p2` | 0 | 1.098s | 266 MB | 69 MB | 279 / 83 MB | `2112b1112ddd4672825881772c60a7bd29c7e1866d55f62d7fa26472aadd0f13` |
| 57 | `D6.CutsD6_s19` | 0 | 0.477s | 198 MB | 23 MB | 228 / 37 MB | `c76c6debf80e74115228018709d40e100c0117244db3d9c17bc568f5fdf4fd2a` |
| 58 | `D6.CutsD6_s20` | 0 | 1.517s | 285 MB | 88 MB | 285 / 88 MB | `e4336d06826632822601525a522fc1e8b5e0441c880122b3b5c1250499a2e8ff` |
| 59 | `D6.CutsD6_s21` | 0 | 1.571s | 285 MB | 85 MB | 297 / 100 MB | `4cba67833b5dc3849d7f04cda3b3ec5a2d57aa666203e5c5d0ac2ccd12c9e6ea` |
| 60 | `D6.CutsD6_s22` | 0 | 1.489s | 284 MB | 87 MB | 287 / 90 MB | `8e87ffc41365a637e3f13f266fa07291ba5d19839cac200a38d790743eb102c6` |
| 61 | `D6.CutsD6_s23` | 0 | 0.504s | 236 MB | 45 MB | 249 / 52 MB | `908915af41ebfae7037e115112e7510e5d4f4b7a5d504d93918d9a232b5b2e78` |
| 62 | `D6.CutsD6_s24_p1` | 0 | 1.471s | 284 MB | 88 MB | 296 / 100 MB | `3b4cc86ec618fd45f0462beedc75511002af8dd2ec1a74887d96ed8abeb9e86c` |
| 63 | `D6.CutsD6_s24_p2` | 0 | 1.156s | 269 MB | 73 MB | 288 / 92 MB | `fdd2690475375bfe12ceabebb8fde5bf3a1c099f92f4aa826fa5512b99106593` |
| 64 | `D6.CutsD6_s24` | 0 | 0.346s | 236 MB | 45 MB | 219 / 31 MB | `827ff84c3305ee2de2fda509736c4fb382b1f5b54ad0306ee0f5016a6a126959` |
| 65 | `D6.CutsD6_s25` | 0 | 1.445s | 279 MB | 82 MB | 281 / 84 MB | `3f2d0365907b1c38326c0bf8e5a02a332e16a5982ff2ed128bc194312dc2349a` |
| 66 | `D6.CutsD6_s26` | 0 | 0.559s | 245 MB | 50 MB | 247 / 51 MB | `139ee12ae8c5f132efde3e8a3fa6cdc6c6aa8176ec62e97b1728927bc61bd371` |
| 67 | `D6.CutsD6_s27` | 0 | 1.46s | 280 MB | 83 MB | 299 / 102 MB | `f7e9f44c481449aa2a6d6f6a98e6e7fb65d6e1ec892f56ab510f172400d2ac28` |
| 68 | `D6.CutsD6_s28` | 0 | 1.208s | 266 MB | 69 MB | 272 / 75 MB | `04429779cea039add40f3e8156c2385ed730ddc5eb9bb9cc79ff6ce37773e6f0` |
| 69 | `D6.CutsD6_s29_p1` | 0 | 1.586s | 286 MB | 90 MB | 298 / 101 MB | `be6bbd7f4e89e029adc1aea7502c4f5d63f09b872131ebae7f9a5fd5cb7e4e26` |
| 70 | `D6.CutsD6_s29_p2` | 0 | 0.864s | 253 MB | 57 MB | 267 / 71 MB | `4a20abdad2bfbbf8342a4ee00b1cc87d6c39f467342548b7dd19363e10706cb5` |
| 71 | `D6.CutsD6_s29` | 0 | 0.357s | 211 MB | 25 MB | 215 / 27 MB | `a5fee4bd7fe76f281ab3b258a120ef899e6d521d44aea20572392cae92fe0e64` |
| 72 | `D6.CutsD6_s30` | 0 | 1.463s | 276 MB | 79 MB | 297 / 99 MB | `8d365867952c8451c676d5e8f21500023a7aa632137aefd741c48e7381d52141` |
| 73 | `D6.CutsD6_s31` | 0 | 1.218s | 290 MB | 89 MB | 279 / 81 MB | `c7862a91aa7f16223f0d6d7a94e131769fa441aee96d8290444a2cd2eb1268ab` |
| 74 | `D6.CutsD6_s32` | 0 | 1.524s | 298 MB | 101 MB | 286 / 89 MB | `359a97b00dc839d8106fef4db5d1342bc826449599361afa1878aa841262987f` |
| 75 | `D6.CutsD6_s33` | 0 | 1.475s | 284 MB | 88 MB | 284 / 88 MB | `536c55b24b7749c1b9d8562d43e3786fa5469bd065c25fdcd67d66fbf74f7b1c` |
| 76 | `D6.CutsD6_s34` | 0 | 1.674s | 289 MB | 92 MB | 281 / 84 MB | `2fede7557447f5e284dd13527fed5f09d8833e4444e6062a0596ba9b1ea4a2a1` |
| 77 | `D6.CutsD6_s35` | 0 | 0.614s | 258 MB | 60 MB | 249 / 52 MB | `da49f08471ad563476a2f70b73e379eaa996563ada2e2598b5bcf2864acb14e7` |
| 78 | `D6.CutsD6_s36` | 0 | 0.507s | 252 MB | 49 MB | 246 / 49 MB | `9cc2d8517ccd1b31c06632549933d98123b5192bf9a620d60511f2747bfc6cf6` |
| 79 | `D6.LeavesD6_Data` | 0 | 12.081s | 511 MB | 308 MB | 511 / 308 MB | `f1676659f58ef59e0e3eac13521fbd4599d39504081c3eba6e0e9f0af7fa148c` |
| 80 | `D6.LeavesD6_Cov` | 0 | 1.155s | 769 MB | 124 MB | 776 / 128 MB | `fcde78a3a26616caaf724db9ab73ee4160370e14affae02be524da87a99d16d0` |
| 81 | `D6.SoundnessC6_D6_Core` | 0 | 1.0s | 755 MB | 117 MB | 772 / 125 MB | `e3169cfadfd676a64a65efd918e6d06bcea149de03937962146eab0685768fa7` |
| 82 | `D6.SoundnessC6_D6_Mathlib` | 0 | 1.73s | 791 MB | 133 MB | 792 / 134 MB | `46f96e5b600500e80a12e15c9dbd120d82f6cc0643d95fcdd59d159b788da089` |

## 5. LRAT Manifest Summary (`392/392 VERIFIED UNSAT`)

- **Manifest file:** `STRC6/d6sat/LRAT_MANIFEST.tsv` (`392` data rows + header, all `cad_rc=20`, all `cake_rc=0`, all `status=s VERIFIED UNSAT`).
- **DIMACS CNF size range:** `nvars` in `[539, 12265]`, `nclauses` in `[1059, 52081]`, total `.cnf` size `123455177` bytes (`117.74 MiB`).
- **LRAT proof sizes:** total uncompressed `152249052` bytes, total `.lrat.xz` `59697844` bytes (`56.93 MiB`); peak single leaf (`n19_r8_p0_5_1_t2m`) = `2,649,296` bytes raw (`2.527 MiB`) / `1,095,192` bytes `.lrat.xz` (`1.044 MiB`).
- **Peak checker/solver RSS:** Phase 2 `cadical` `23.55 MB`, Phase 2 `cake_lpr_safe` `195.99 MB`, Phase 4 cold `.lrat.xz` replay `cake_lpr_safe` `195.85 MB` (`392/392 VERIFIED UNSAT`).
- **Phase 3 Independent Encoding:** Binary Totalizer + suffix-SB2 verification (`5/5` SAT controls OK, `3/3` mirrors UNSAT, `392/392` leaves `s VERIFIED UNSAT`, peak `cake_lpr` RSS `211.93 MB`).

## 6. Phase 4 Adversarial Tamper Suite (`10/10` Rejected)

| ID | Test Case | Expected Outcome | Result (`rejected`, `rc`) |
|---|---|---|---|
| `T01` | Truncated LRAT | Rejected | `rejected=True`, `rc=0` |
| `T02` | Bit-flipped LRAT | Rejected | `rejected=True`, `rc=0` |
| `T03` | Cross-leaf LRAT swap | Rejected | `rejected=True`, `rc=0` |
| `T04` | Flip cited CNF clause 7 literal vs LRAT | Rejected | `rejected=True`, `rc=0` |
| `T05` | Header clause count mismatch | Rejected | `rejected=True`, `rc=AssertionError` |
| `T06` | Empty clause rejected by DIMACS audit | Rejected | `rejected=True`, `rc=AssertionError` |
| `T07` | Out-of-range literal rejected | Rejected | `rejected=True`, `rc=AssertionError` |
| `T08` | Tampered leaf count rejected by Lean kernel | Rejected | `rejected=True`, `rc=1` |
| `T09` | Tampered sharpness bound rejected by Lean kernel | Rejected | `rejected=True`, `rc=1` |
| `T10` | Witness checker rejects |C|=20<21 and C6 | Rejected | `rejected=True`, `rc=AssertionError` |

- Note: `T08` (`bad_len`) and `T09` (`bad_hairy`) both verified `Type mismatch` from the Lean v4.33.1 kernel.

## 7. Deviations & Engineering Notes

1. **Pure-`Nat` Sort Key (`leafKeyD6`) & Analytic Distinctness (`LeafParamsD6.specId_inj`):** Under Lean `v4.33.1` `module` + `--setup` (omitting `.olean.private`), `Nat.repr` / `Nat.toDigits` definitions in `Init` are not `@[expose]`, preventing `decide` on `String` leaf IDs. Each leaf carries a deterministic injective `Nat` sort key `leafKeyD6` checked by `decide`, and `LeafParamsD6.specId_inj` proves string `leafIdD6` `Nodup` analytically via `Nat.underscore_not_in_toDigits` and `Nat.ofDigitChars_ten_toDigits`.
2. **Shard Chunking & Bucketed Coverage (`36` shards, `54` `CutsD6_*` modules):** To avoid kernel `maxRecDepth` / `>1 GB` memory spikes on `List.all` / `decide`, the `392` `leafKeyD6`-sorted leaves were partitioned into `36` shards (`<= 60` leaves/shard), each of the `9` leaves with `> 400` cuts was split into `_p1`/`_p2` submodules (`<= 400` tuples), and `LeavesD6_Data` proves sortedness/validity per bucket (`shardBucketByN`, `n`-ranges `<= 8`), keeping `LeavesD6_Data` at `511 MB` `VmHWM` (`12.08s`).
3. **Plain Emitter Execution:** `EmitC6_D6_s01..s36.lean` are non-`module` plain Lean files invoked *without* `--setup` (`-j1 -M 1400 -s 65536 -DElab.async=false`), importing compiled `module` `D6.EmitCore_D6` + `D6.CutsD6_sXX` (`<= 471 MB VmHWM`).
4. **Phase 4 Audit Refinements:** `HASHES.sha256` excludes `HASHES.sha256`, `BUILD_REPORT.md`, and mutable `BUILD_PROGRESS.md` (appended by `run_low` calls during `replay.sh`), keeping `sha256sum -c HASHES.sha256` valid both before and after `replay.sh`. `T04` flips the first original CNF clause (`cid=7`) actually cited as a binary LRAT hint in `lratA_orig` (clause 1 was unused in that proof), and `T09` includes `open scoped Classical` so Lean checks `D6.hairyK5Graph6_edges_card` type mismatch cleanly.

## 8. Clean Replay Script (`STRC6/d6sat/replay.sh`) & Verification State

```bash
#!/usr/bin/env bash
set -euo pipefail
python3 -B /workspace/research/STRC6/d6sat/tools/run_p4_audit.py
```
- `cd /workspace/research/STRC6/d6sat && sha256sum -c HASHES.sha256`: `158` files verified, `158` OK, `0` failed.
- `/workspace/research/STRC6/d6sat/OLEAN_HASHES_build.sha256`: `82/82` live `.olean` SHA-256 == cold `.olean` SHA-256.
- Workspace check: `/tmp/D6AUDIT` removed (`False`); `0` `.cnf`/`.lrat`/`.lrat.xz`/`.olean`/`.ir` files in `/workspace/research/STRC6/d6sat` (`2.6M`).

Status: READY FOR VERIFY
