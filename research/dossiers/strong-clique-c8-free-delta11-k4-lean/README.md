# C₈-free strong cliques: ω′₂ ≤ 7(Δ − 3) for Δ ≥ 11 (k = 4, Lean)

**Status: native, Neon review pending.** Stacked on #244 (Δ ≥ 12, commit 8036208), which is stacked on #237. Do not merge.

- Result: CvBKP Conjecture 7 at k = 4 now holds for Δ ≥ 11; #244 had Δ ≥ 12. Every C₈-free graph with maximum degree
  ≤ Δ, Δ ≥ 11, has ω′₂ ≤ 7(Δ − 3). The bound is sharp (hairy K₇; 56 edges at Δ = 11).
- Lean, unconditional. Axioms ⊆ {propext, Classical.choice, Quot.sound}; no `sorry`, `admit`, `native_decide`, SAT, or
  `decide` over graphs (`decide` only on concrete `Fin` data and closed natural-number arithmetic such as `Nat.choose 7 2`).
- Size: 105 new modules in `lean/K4D11/` (about 21,600 lines; about 18,100 of them are generated case trees: the 76
  `W70P*` modules, `HC7S_0..3` and `QFin`). They sit on top of #244's `K4D12`, #237's `K4D13` and #226's 21 `KGen` +
  38 `KGLow` modules, all used unchanged.
- Stability and uniqueness at Δ = 11 are **not** proved.

## Headline

```lean
theorem K4D11.c8free_strongClique_le_d11
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 11 ≤ Δ) (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3)
```

Also: `c8free_strongClique_le_maxDegree_d11`, `c8free_strongClique_le_fin_d11`, `hairyKDelta_attains_d11` (sharp for all
Δ ≥ 11), `boundary_k4_d11` (`KGLow.hairyKDelta 4 11` has 56 edges and maximum degree 11), `empty_graph_nonvacuity_d11`,
and reusable lemmas: `l8_23` (8 vertices, ≥ 23 edges ⇒ C₈), `lemmaB` (C₈-free on 9 vertices with ≥ 24 edges ⇒ exactly 24
and a K₇), `c8free_10_11_le_34` (C₈-free on 10 or 11 vertices ⇒ ≤ 34 edges), `hc7_fin7`, `lemmaQ`, `w70_refute`,
`w5_refute`, `sparse43`, `cell52_refute`.

## Proof outline (`proof/PROOF_K4D11.md`)
For Δ ≥ 12 the headline is #244's theorem. At Δ = 11, take #226's Tutte–Berge barrier U with |U| + T ≤ 7 (cell map §1):
- **T ≥ 4 (Wall 1):** |C| ≤ 11|U| + h₁₁(T) with h₁₁ = (0, 3, 10, 21, 24, 34, 42, 56): h₁₁(4) = 24 by `l8_23` and
  Lemma B, h₁₁(5) = 34 by the (2,5) bound (a vertex of degree ≤ 3 reduces to 10 vertices; a cut vertex leaves two sides
  of ≥ 5 vertices; otherwise the graph is 2-connected and Dirac gives a long cycle). Cell (3,4) uses a K₇ of C-edges
  and the generalised cell bound `cell_gen`.
- **T = 3:** |U| ≤ 3 gives ≤ 54; |U| = 4 with e(H − U) ≤ 12 gives ≤ 56; e(H − U) ≥ 16 is the dense cell (`cell_gen`);
  the sparse sub-cell 13 ≤ e(H − U) ≤ 15 is `sparse43` (every n_x ≥ 9; a generated 42-leaf tree finds a 4-cycle of
  non-edges, or one with a single edge realised by a detour, or a contradiction).
- **T ≤ 2 (Wall 2):** #244's staircase accounting at Δ = 11, with three re-routed cells: (7,0) by **Lemma W70**
  (explicit-witness case trees, 6,159 leaves in 76 modules), (5, T ≤ 2) with e(H − U) ≤ 7 by **Lemma W5**, and (5,2)
  with a 5-vertex component Q carrying ≥ 8 C-edges by **Lemma Q** (`Cell52`: no vertex has n ≤ 2; a 2-path in G[U]
  gives Lemma Q, otherwise G[U] is a matching and four vertices with n ≥ 6 span a 4-cycle of non-edges ⇒ C₈).

## Provenance and review status
- **Everything is native** (the coordinating session, 2026-11-30 to 2026-12-01): paper proof, plan, critique, Lean build
  and verification. The agy models (Neon, Hydrogen) were quota-locked, so no agy session touched this PR. Decision to
  proceed natively: Dee, "do whatever you recommend" (2026-12-01).
- **Verification V1–V6 was by the same session, so it is not independent** (`audit/VERIFY_NATIVE.md`).
- **Neon review pending:** a fresh Neon review of the proof and a fresh Neon verify of the build will run after the agy
  quota resets; results will be appended here and to the PR.

## Memory cap note (from `audit/README_NOTES.md`)
Every kept module was built under the 1000 MiB VmHWM cap (largest kept module: 965.4 MiB, `W70P4_15`). One failed
attempt went over it: the first layout of `K4D11.W70P3_00` (280 leaves) peaked at 1287.2 MiB VmHWM (2026-11-30 20:34
PST; anon 677 MB + file-backed 609 MB). The memory guard did **not** stop it: the guard kills on anon+shmem > need+150 =
750 MB, and this run stayed at 676 MB, so it finished rc 0. Its olean was discarded; the W70 trees were re-split to ≤ 100
leaves per module, and the rebuilt W70P3_00 peaked at 872.2 MiB. Two other over-cap test runs (W70P2_00 with a raw
omega, 1359.6 MiB; a scratch file, 1361.6 MiB) were stopped by the guard (rc 137). No olean from any over-cap run is in
the build. The cap is enforced by the per-module VmHWM check in `audit/BUILD_PROGRESS.md`, not by the guard alone. On
2026-12-01 the highest failed attempt was 990.2 MiB (a scratch test, rc 1, no olean kept).

## Verification (native)
- **V1, cold replay:** `tools/replay.sh` rebuilt all 105 modules from a fresh copy of the sources into an empty
  directory; 105/105 `.olean` byte-identical to the build (`audit/OLEAN_HASHES_{build,replay}.sha256`). The 107 upstream
  oleans (35 K4D12 + 13 K4D13 + 38 KGLow + 21 KGen) match the manifests of #244 and #237 bit-for-bit
  (`tools/verify_upstream.py`). A first comparison showed 5 path-only differences (linter warnings that store the
  source path); those modules now switch the linters off, were rebuilt, and the replay was rerun from scratch.
- **V2, axioms:** `lean/axioms.out`, 19 declarations, all `[propext, Classical.choice, Quot.sound]`.
- **V3, hygiene:** no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`
  (`audit/hygiene.out`). The only `set_option`s silence linters.
- **V4, statement fidelity:** `lean/audit/AuditTypes.lean` prints the headline types and restates the headline (and
  the 56-edge sharpness at Δ = 11) in plain Mathlib, closed by the theorem (`audit/types.out`).
- **V5, tampers:** 17 tampers, all rejected with a Lean elaboration error at the expected module: threshold 11 → 10
  (headline, `Fin` form), bound − 1, cycle 8 → 9, degree Δ + 1, h₁₁(5) 34 → 33, `l8_23` 23 → 22, Lemma B 24 → 23, (2,5)
  bound 34 → 33, `miss4` 18 → 17, `qp3_fin5` 8 → 7, W5 out ≤ 7 → ≤ 8, `sparse43` out ≤ 15 → ≤ 16, Lemma Q n ≥ 3 → ≥ 2,
  and removal of C₈-freeness, of the degree bound, and distance ≤ 2 → ≤ 3. A `sorry` inside `lemmaQ`, `hc7_fin7` and
  `w70_refute` each shows up as `sorryAx` in the headline's axioms (`audit/tamper_results.json`). Caveat: the 11 → 10
  rejections show only that this proof needs Δ ≥ 11.
- **V6, portable clean rebuild:** `lean/replay_k4d11.py` was run end to end from an empty output directory on a merged
  source tree (#226's `lean/KGen`, `lean/KGLow`, #237's `lean/K4D13`, #244's `lean/K4D12`, this `lean/K4D11`): `REPLAY
  OK`, 208 modules, then both audits. K4D11 oleans 105/105 identical to the build; upstream 102/103 identical, the one
  difference being #237's `Arith_D13`, whose olean embeds its source path (as documented in #237 and #244); axioms output
  identical to V2 (`audit/OLEAN_HASHES_dossier.sha256`, `audit/vmhwm_dossier_replay.tsv`).
- **Memory:** every Lean start waited for `sched/memacct.py` effective_free ≥ 0 and went through the memory-capped
  runner, one Lean process at a time. Every kept module is under 1000 MiB: build peak 965.4 MiB (`W70P4_15`), V1 peak
  955.5 MiB, V6 peak 957.0 MiB (`W70P4_15`); outside the 76 generated `W70P*` modules the build peak is 885.6 MiB
  (`W70Graph`). See the memory cap note above for the one discarded over-cap attempt.

## Reproduce

Run from this dossier, using an existing **direct Lean 4.33.1 binary** and a verified cache at the Mathlib revision in
`lean/MATHLIB-REVISION.txt`. `MLP` must contain the colon-separated dependency `.lake/build/lib/lean` directories
and the toolchain's `lib/lean` directory. The scripts do not install a toolchain or download a cache.

```bash
LEAN_BIN=/path/to/lean-4.33.1/bin/lean
MLP="/path/to/mathlib/.lake/build/lib/lean:/path/to/other/dependencies/.lake/build/lib/lean:/path/to/lean-4.33.1/lib/lean"
mkdir S
cp -r ../strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGen \
  ../strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow \
  ../strong-clique-c8-free-delta13-k4-lean/lean/K4D13 \
  ../strong-clique-c8-free-delta12-k4-lean/lean/K4D12 lean/K4D11 S/
python3 -B lean/replay_k4d11.py --lean "$LEAN_BIN" --mathlib-path "$MLP" --src S --out replay-portable \
  --audit lean/audit/AuditAxioms.lean lean/audit/AuditTypes.lean
python3 -B checks/w70tree_verify.py
bash lean/audit/hygiene.sh </dev/null
bash tools/replay.sh replay-certified --lean "$LEAN_BIN" --mathlib-path "$MLP"
```

Use fresh output directories. The portable driver builds all 208 modules in the dependency closure and both audits.
Every invocation must have a measured, nonzero peak at most **1000 MiB**, taking the larger of sampled VmHWM and
fork-isolated child `ru_maxrss`; this includes the audits. The axiom audit must report every requested declaration and
use only `propext`, `Classical.choice`, and `Quot.sound`. An optional `--wrap "CMD"` must wait for its Lean child and
propagate its exit status.

`tools/replay.sh` assembles the same sources from the sibling dossiers, runs that driver with both audits, runs the
107-file hygiene check, and requires exact parity of all 105 K4D11 oleans with `audit/OLEAN_HASHES_build.sha256`.
A missing/empty manifest, hash mismatch, audit failure, incomplete hygiene coverage, or memory violation fails the
command; only a complete pass prints `REPLAY_DONE`. Upstream sources are rebuilt as well; their path-sensitive
`K4D13.Arith_D13` artifact is outside the K4D11 parity manifest, as documented above.

The remaining historical drivers in `tools/` still use the original build machine's paths; they are not invoked by
these commands. `checks/` holds the Python cross-checks (`checks/CHECKS.sha256`; the McKay "Combinatorial Data" page
`checks/external/extremal.html` used by one check is not redistributed and is left out of the manifest).

## Not covered
k = 4 with 7 ≤ Δ ≤ 10 is still open. Stability and uniqueness at Δ = 11 are not claimed.

## Prior work
No new literature search was run for this PR; #220's search (see its `audit/PRIOR_WORK.md`) applies, with the same caveats.

**Neon peer review (2026-12-03):** audit/NEON_REVIEW_265.md, ACCEPT-AFTER-FIXES with 0 blocking findings; errata and fixes in proof/CRITIQUE_K4D11.md (docs, audit and replay scripts only; no Lean source or olean changed).
