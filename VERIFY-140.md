# PR #140: verification receipt

**Verdict: PARTIAL (headline).** The pull request makes three claims, S, T and M (§2). Lean states all three exactly, but they are not Lean theorems. Lean proves each claim from two inputs that it does not prove:
- Part (1) of Ducoffe–Dumitru Theorem 5.1, and for T also part (3): an external computer verification.
- One finite gap proposition per claim, covering orders 41 to 49. The dossier settles these by written proofs and exact C++17 enumerations. This lane replayed them but did not formalize them.

The largest faithful increment is proved in full:
- the dossier's radius-three theorem, in its exact statement;
- the order bounds and parities;
- the adjacent-hub reduction;
- the three reductions.

| Bar item | Result |
|---|---|
| Headline theorem proved | **Not met.** `SingleHubTheorem`, `TwoDegreeFourTheorem` and `MixedHubTheorem` are proved only from `DucoffeDumitruOrder40`, `DucoffeDumitruCubic48` and the three gap propositions (§5, §7). |
| Headline stated exactly, no weakening | **Met.** The three claims are stated exactly (§5). Each unproved input is a separate named proposition and enters as an explicit hypothesis. |
| Largest components proved | `radius_three` (the dossier's radius-three theorem, exact statement); the order bounds and parities; `degree_deleteEdges_eq_three`; and the three reductions (§7) |
| CI builds the new Lean | Yes, through `lean/Mathproofs.lean`. CI is green on `648fe57a5` (§13). |
| Fresh build on the pinned toolchain, empty build directory | **Met.** 230 modules, then `+Main`, then the default target: all exit 0, starting from an empty build directory (§8) |
| No `sorry`, `admit` or `native_decide` | None (§10) |
| `#print axioms` | Only `propext`, `Classical.choice` and `Quot.sound`, for every one of the 625 constants of the new modules (§11) |
| `leanchecker` replay | 7 of 7 modules exit 0, with no output; the negative control fails as it should (§12) |
| Paper PDF | `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.pdf`: 8 pages, sha256 `f2762bd6…` (§15) |

**The exact remaining gap.** Lean proves:
- `singleHubTheorem_of : DucoffeDumitruOrder40 → SingleHubGap → SingleHubTheorem`
- `twoDegreeFourTheorem_of : DucoffeDumitruOrder40 → DucoffeDumitruCubic48 → TwoDegreeFourGap → TwoDegreeFourTheorem`
- `mixedHubTheorem_of : DucoffeDumitruOrder40 → MixedHubGap → MixedHubTheorem`

So the headline needs exactly the following five propositions. None of them is proved in Lean.

| Proposition | Content | Settled outside Lean by |
|---|---|---|
| `DucoffeDumitruOrder40` | Ducoffe–Dumitru Theorem 5.1(1): a nonempty graph of minimum degree at least three and order at most 40 has a dyadic cycle. | Ducoffe–Dumitru's SAT-modulo-symmetries computation. Neither the dossier nor this lane replays it. |
| `DucoffeDumitruCubic48` | Theorem 5.1(3): a nonempty cubic graph of order at most 48 has a dyadic cycle. | The same computation |
| `SingleHubGap` | Claim S's hypotheses, a vertex at distance four from the hub, and 41 ≤ n ≤ 46 imply a C4 or a C8. | `single-hub/PROOF.md`: written proofs at n = 45 and 46, and a C++ enumeration of 4,904 cases at n = 41–44 |
| `TwoDegreeFourGap` | Claim T's hypotheses, nonadjacent hubs, and n ∈ {42, 44, 46, 48} imply a dyadic cycle. | `two-degree-four/N46-PROOF.md` (written proofs at 46 and 48) and `N42-N44-PROOF.md` (C++ enumerations at 42 and 44) |
| `MixedHubGap` | Claim M's hypotheses and n ∈ {41, 43, 45, 47, 49} imply a C4 or a C8. | `mixed-hubs/PROOF.md` (written proofs at 47 and 49, C++ at 45), `N43-PROOF.md` (C++ at 43) and `N41-ENUMERATION.md` (C++ at 41) |

**Run details**
- Lane: math-verify-140 (verification and formalization), on nibbles, 2026-12-10.
- PR: #140 in `derekblair/math-proofs`, "Add exact Erdős–Gyárfás diameter-four hub dossiers". Base `master`, **draft**, open, created 2026-11-29. It has no comments and no reviews.
- Branch: `peter/eg-diameter-four-hubs-20261129`.
- Head at the start: `6d722ee8b9b106f630f692feebe413861d25b863`.
- Master merged in: `07cd3e281292b9e13387a5982d4298a4bdfb8d5c`, giving merge commit `bcbac04b5f03caf0d5d43f66b2ccb3050bfdbcfe` (§3).
- Lean head: **`648fe57a5a007eb9eb0953e62b56b67539d5307d`**. The commit that adds this receipt changes no Lean file.
- The lane changed no file of the dossier. `git diff 6d722ee8b 648fe57a5 -- research/eg-diameter-four-hubs` is empty.

## 1. What the pull request contains

At `6d722ee8b` the PR adds 38 files and 4,279 lines, all under `research/eg-diameter-four-hubs/` (written `D/` below). It touches no other file.

| Group | Files |
|---|---|
| Overview | `D/README.md`, `D/replay.sh` |
| S, single hub (13 files) | `single-hub/README.md`, `RADIUS-THREE.md` and `PROOF.md`; the C++ files `41.cpp`, `42.cpp`, `44.cpp` and `odd.cpp`; the Lean files `Deficit.lean` and `RimSaturation.lean`; `MATHLIB-REVISION.txt`, `EXPECTED-SHA256`, `SHA256SUMS` and `replay.sh` |
| T, two degree-four hubs (11 files) | `two-degree-four/README.md`, `N46-PROOF.md` and `N42-N44-PROOF.md`; the C++ files `n42-t0.cpp`, `n42-not0.cpp`, `n44-t0.cpp` and `n44-not0.cpp`; the Lean file `Deficit.lean`; `EXPECTED-SHA256`, `SHA256SUMS` and `replay.sh` |
| M, mixed hubs (12 files) | `mixed-hubs/PROOF.md`, `N43-PROOF.md`, `N41-ENUMERATION.md` and `RUN.log`; the C++ files `n45.cpp`, `n43-t0.cpp`, `n43-regular.cpp`, `n43-irregular-canon.cpp` and `n41-final.cpp`; `EXPECTED-SHA256`, `SHA256SUMS` and `replay.sh` |

The three dossier Lean files target Lean 4.27.0. They lie outside `lean/`, and CI does not build them. By the dossier's own account they check counting and saturation lemmas only. `D/README.md`: "The main results are **written proofs with exact C++17 replay**, not end-to-end Lean formalizations."

## 2. Headline claims (exact)

The PR title is *Add exact Erdős–Gyárfás diameter-four hub dossiers*. `D/README.md` lists three degree profiles. Each claim, in the words of its own document:

- **S**, `D/single-hub/README.md`: "Let G be a finite connected simple graph of diameter at most four with exactly one vertex of degree greater than three and all other vertices cubic. Then G contains a simple cycle of power-of-two length. If its order exceeds 40, it contains C4 or C8. Triangles are allowed."
- **T**, `D/two-degree-four/README.md`: "Every connected finite simple graph with diameter at most four, two degree-four vertices, and all other vertices cubic has a cycle of power-of-two length. Triangles are allowed."
- **M**, `D/mixed-hubs/PROOF.md`: "Let G be a finite simple graph of diameter at most four, with one vertex of degree four, one of degree five, and all others cubic. […] In particular every graph in scope has a dyadic cycle, and at order greater than 40 it has a C4 or C8."
- **Radius three**, the component proved in full here, `D/single-hub/RADIUS-THREE.md`: "Let G be a finite connected simple graph in which every vertex except h has degree three and h has at least one neighbor. Suppose all vertices are within distance three of h. There is a simple C4 or C8. This proof does not assume a bound on the ambient diameter, the positive degree of h, or triangle-freeness."

The dossier invokes Ducoffe–Dumitru, *Towards a more structured search for Erdős–Gyárfás counter-examples*, arXiv:2609.28594v1 (23 September 2026), at small orders. Theorem 5.1 there reads: "Let G be a graph of order n and minimum degree at least three, such that at least one of the following conditions holds: (1) n ≤ 40; (2) G is bipartite and n ≤ 66; (3) G is cubic and n ≤ 48. Then G contains a cycle whose length is a power of two." The dossier uses parts (1) and (3).

## 3. Merge of master

The worktree `<worktree>` was on a detached HEAD at `6d722ee8b`. Before the merge:
- the merge base with `origin/master` was `e49cbaf4d`;
- the branch had 3 commits of its own;
- master was 799 commits ahead.

`origin/master` (`07cd3e281`) was merged in as `bcbac04b5` ("Merge master into the diameter-four hub dossier branch"), whose parents are `6d722ee8b` and `07cd3e281`. There were no conflicts. The branch touches only `research/eg-diameter-four-hubs/`, which master does not contain. `git diff --stat 07cd3e281 bcbac04b5` shows exactly the 38 dossier files: "38 files changed, 4279 insertions(+)".

Both pushes were fast-forwards:
- `git push origin HEAD:refs/heads/peter/eg-diameter-four-hubs-20261129` (`6d722ee8b..bcbac04b5`) exited 0;
- the Lean commit followed the same way (`bcbac04b5..648fe57a5`).

Before each push, `git ls-remote` confirmed that the remote head was the expected parent. CI was green on the merge (§13).

## 4. Independent re-derivation

**Radius-three theorem (proved).** It was re-derived and then formalized, and the Lean proof is the check. The argument is in the paper's §3:
- Assume there is no C4 and no C8. Let P, Q and R be the vertices at distance 1, 2 and 3 from h.
- Each q ∈ Q has exactly one neighbour in P, its label ℓ(q), since a second one closes a C4 through h. No three vertices of Q share a label, because each vertex of P is cubic and adjacent to h.
- **The four-edge rule** (`Hyp.four_edge`). Let q1 a b c q2 be a path with q1, q2 ∈ Q and a, b, c at distance at least two from h. Then ℓ(q1) = ℓ(q2), since otherwise h ℓ(q1) q1 a b c q2 ℓ(q2) is a C8.
- **A cycle lemma** (`exists_cycle`). Let a symmetric irreflexive relation give every element of a finite set exactly two neighbours. Then a non-backtracking walk is periodic with period L ≥ 3, and f(i) = f(j) exactly when i ≡ j (mod L).

The six steps are:
1. No vertex of R has two neighbours in R (`Hyp.no_R2`).
2. The Q-neighbours of an R-vertex with an R-neighbour have no Q-neighbours (`Hyp.no_QQ_at_paired`).
3. No vertex of R has an R-neighbour (`Hyp.no_paired`).
4. R is empty (`Hyp.no_R`).
5. Every vertex of Q with two Q-neighbours lies in a triangle with three distinct labels (`Hyp.triangle`, `Hyp.tri_lab`), and every vertex of P has a P-neighbour (`Hyp.P_matched`).
6. A neighbour of h then closes a C8 (`Hyp.false_of_hyp`).

The dossier's `RADIUS-THREE.md` argues through the same objects: labels, the four-edge rule, "R is a matching plus isolated vertices", paired R-vertices and the dual graph J. The re-derivation follows the same route in a different arrangement: one cycle lemma serves Steps 1, 3 and 5. Its statement is exactly the dossier's (§5).

**Order bounds and parities (proved).** These were re-derived by breadth-first counting from a root x:
- For i ≥ 1, |L_{i+1}(x)| ≤ Σ_{u∈L_i(x)} (deg u − 1).
- Suppose every vertex is within distance four of x, the vertices within distance two of x are cubic, and the vertices at distance three have degree at least three. Then n ≤ 46 + Σ_{u∈L_3(x)} (deg u − 3) (`card_le_moore`).

The bounds follow:
- **S.** Rooting at a vertex at distance four from the hub gives n ≤ 46.
- **T and M.** The radius-two balls satisfy |B_2(v)| + (deg v − 3) ≤ 1 + 3 deg v + Σ_w (deg w − 3) (`card_ball_two_add_le`). So once n exceeds 28 in T, or 32 in M, some vertex is at distance at least three from both hubs. Rooting there gives n ≤ 48 in T and n ≤ 49 in M.
- **Parity.** The handshake identity makes n even in T and odd in M.

The dossier reaches the same bounds through an exact deficit identity. `N46-PROOF.md` gives n + 14a1 + 6a2 + 2a3 + 10b2 + 4b3 + b4 = 46 + t, for example. The Lean proof needs only the inequality.

**Reductions (proved).**
- **S.** If the hub has eccentricity at most three, the radius-three theorem applies. Otherwise n ≤ 46, and either Theorem 5.1(1) or `SingleHubGap` applies.
- **T.** If the hubs are adjacent, deleting their edge leaves a cubic graph of order at most 48. Theorem 5.1(3) gives it a dyadic cycle, and that cycle is a cycle of G. If the hubs are not adjacent, n ≤ 48 and n is even, and either Theorem 5.1(1) or `TwoDegreeFourGap` applies.
- **M.** n ≤ 49 and n is odd, and either Theorem 5.1(1) or `MixedHubGap` applies.

**Not re-derived in this lane.** This lane did not re-derive the written gap proofs (S at orders 45 and 46, T at 46 and 48, M at 47 and 49). It did not re-implement the six enumerations either. It did replay the enumerations: every output matches its recorded digest, and both empty shards were traced to the documented screening (§14, Appendix B). It checked Ducoffe–Dumitru Theorem 5.1 against the arXiv text but did not replay it.

## 5. Statement fidelity

All Lean names are in the namespace `MathProofs.ErdosGyarfas.DiameterFour`. §11 gives the statements verbatim.

| Claim | Lean | Fidelity |
|---|---|---|
| S | `SingleHubTheorem` | **Exact.** The degree profile "one vertex of degree greater than three, all others cubic" is `3 < G.degree h` and `∀ v, v ≠ h → G.degree v = 3`. "Finite connected, diameter at most four" is `Fintype V` and `DiamLE G 4`, that is `G.Connected ∧ ∀ u v, G.dist u v ≤ 4`. For a nonempty vertex type this is `G.ediam ≤ 4` (`diamLE_iff_ediam_le`), and connectivity forces nonemptiness. "A simple cycle of length m" is `HasCycleOfLength G m`, a closed walk with `Walk.IsCycle` of length m. The order condition "exceeds 40" is `40 < Fintype.card V`. **Stated, not proved.** |
| T | `TwoDegreeFourTheorem` | **Exact.** "Two degree-four vertices, and all other vertices cubic" is `h ≠ k`, `G.degree h = 4`, `G.degree k = 4` and `∀ v, v ≠ h → v ≠ k → G.degree v = 3`. **Stated, not proved.** |
| M | `MixedHubTheorem` | **Exact.** The degrees force `h ≠ k`. **Stated, not proved.** |
| Radius three | `radius_three` | **Exact, proved.** "h has at least one neighbor" is `0 < G.degree h`. "All vertices are within distance three of h" is `∀ v, G.dist h v ≤ 3`, together with `G.Connected`. Mathlib's `dist` is 0 between unreachable vertices, so connectivity must be stated separately, and the claim assumes it. |
| Theorem 5.1(1) | `DucoffeDumitruOrder40` | **Faithful; a hypothesis.** It adds `[Nonempty V]`, which "a graph of order n and minimum degree at least three" presupposes. Without it the statement is false: the empty graph vacuously has minimum degree three and has no cycle. |
| Theorem 5.1(3) | `DucoffeDumitruCubic48` | **Faithful; a hypothesis.** It adds `[Nonempty V]` for the same reason. |
| S, orders 41–46 | `SingleHubGap` | **A hypothesis.** This is the eccentricity-four branch of `single-hub/PROOF.md` at orders above 40, with its conclusion C4 or C8. |
| T, orders 42–48 | `TwoDegreeFourGap` | **A hypothesis.** It needs only a dyadic cycle, the claim's own conclusion. `N46-PROOF.md` and `N42-N44-PROOF.md` assume no dyadic cycle and reach a contradiction. |
| M, orders 41–49 | `MixedHubGap` | **A hypothesis.** The conclusion is C4 or C8, as in `mixed-hubs/PROOF.md`, `N43-PROOF.md` and `N41-ENUMERATION.md`. |

Each gap proposition is exactly what its reduction still needs, and each is implied by what the dossier's documents claim. No headline statement is weakened: every unproved input is a separate named proposition.

## 6. Prior art

The dossier cites one earlier result, Ducoffe–Dumitru Theorem 5.1, and uses it only at the orders it covers. The dossier makes no priority claim. This lane searched arXiv and the web, in standard and extended web searches, and read the bibliography of Ducoffe–Dumitru.

| Work | Result | Relation to S, T, M |
|---|---|---|
| Ducoffe–Dumitru, arXiv:2609.28594 (2026) | Theorem 5.1: orders at most 40; bipartite graphs to 66; cubic graphs to 48 | Covers orders at most 40 in all three profiles, and adjacent hubs in T. Used here as a hypothesis. |
| Carr, arXiv:2508.19302 (2025) | *Cycles of Length 4 or 8 in Graphs with Diameter 2 and Minimum Degree at Least 3* | Diameter two only |
| Carr, arXiv:2605.22844 (2026) | Minimal counterexamples are predominantly cubic | Structural; no diameter result |
| Balaji, Zenodo 10.5281/zenodo.21190438 (2026) | The conjecture holds up to 31 vertices | Subsumed by Theorem 5.1(1) |
| Tranquilli, arXiv:2608.02675 (2026) | Cubic bipartite counterexamples have at least 60 vertices | Bipartite cubic graphs only |
| Garcia, arXiv:2609.04686 (2026) | Small graphs without power-of-two cycles; bounds for f(k) | A different problem |
| Gao–Shan, arXiv:2410.22842 | Graphs without long induced paths | A different class |
| Burkhart, arXiv:2611.05060 (2026) | Odd-order Cayley graphs | A different class |
| Heckman–Krakovski (2013) | 3-connected cubic planar graphs | A different class |

The search found no result on graphs of diameter three or four, and none on these degree profiles at orders 41–49. **The claims do not appear to be already known.** The only parts that are known are those Theorem 5.1 covers.

## 7. The Lean formalization

Commit `648fe57a5`, "Prove the radius-three theorem and reduce the diameter-four hub profiles in Lean", changes 8 files and adds 2,113 lines:

| File (`lean/MathProofs/ErdosGyarfas/…`) | Lines | Content |
|---|---:|---|
| `DiameterFour.lean` | 19 | Umbrella module |
| `DiameterFour/Basic.lean` | 150 | `HasCycleOfLength`, `HasDyadicCycle`, `DiamLE`, `diamLE_iff_ediam_le`, the C4 and C8 constructors, monotonicity of cycles, breadth-first parents |
| `DiameterFour/NonBacktracking.lean` | 280 | `exists_cycle`, the cycle lemma |
| `DiameterFour/RadiusThree.lean` | 1139 | `radius_three`, through the structure `Hyp` and Steps 1–6 |
| `DiameterFour/Layers.lean` | 204 | Distance layers and balls: `card_layer_succ_le`, `card_le_moore`, `card_ball_two_add_le`, `exists_far`, the handshake identity |
| `DiameterFour/Statements.lean` | 105 | The eight propositions of §5 |
| `DiameterFour/Reduction.lean` | 213 | The order bounds and parities, `degree_deleteEdges_eq_three`, and the three reductions |

`lean/Mathproofs.lean` gains `import MathProofs.ErdosGyarfas.DiameterFour`, so the default target `mathproofs` builds the new modules. The scope document is `lean/docs/erdos-gyarfas-diameter-four-hubs.md`.

## 8. Fresh build (pinned toolchain, empty build directory)

The tree is a `git archive` export of `lean/` at `648fe57a5`, in `<scratch>/fresh/lean`. Its 338 tracked files are blob-identical to the commit: `git hash-object` was compared with `git ls-tree -r 648fe57a5 lean`, giving 0 mismatches, and there were no other files outside `.lake`. The dependency packages were copied into `.lake/packages`:
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`;
- the other entries pinned in `lean/lake-manifest.json`.

They were used as prebuilt, and Mathlib was not rebuilt. `.lake/build` was **absent** at the start. The toolchain is `leanprover/lean4:v4.35.0` (`lean/lean-toolchain`).

The repository's modules were built one `lake build` at a time, as the shared machine requires:
- one `lake build +<module>` per module of `Main`'s local import closure, 230 modules in topological order;
- then `lake build +Main`;
- then the default target, `lake build`.

```sh
cd <scratch>/fresh/lean
while read -r m; do lake build "+$m" || exit 1; done < main-deps-order.txt
lake build +Main
lake build
```

**All 232 invocations exited 0** (2026-12-10T23:11:05Z → 2026-12-10T23:37:57Z; summed wall time 26.8 min). The peak resident set was 11,952 MiB, at `MathProofs.Erdos86.NonOdd682`. The final summary line is `ALL_EXIT=0`.

The new modules and the final targets:

| # | Module | Exit | Wall (s) | Max RSS (MiB) |
|---:|---|---:|---:|---:|
| 151 | `MathProofs.ErdosGyarfas.DiameterFour.Basic` | 0 | 1.9 | 1950 |
| 152 | `MathProofs.ErdosGyarfas.DiameterFour.Statements` | 0 | 1.9 | 1923 |
| 153 | `MathProofs.ErdosGyarfas.DiameterFour.Layers` | 0 | 2.0 | 1955 |
| 154 | `MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking` | 0 | 2.1 | 1815 |
| 155 | `MathProofs.ErdosGyarfas.DiameterFour.RadiusThree` | 0 | 3.8 | 2191 |
| 156 | `MathProofs.ErdosGyarfas.DiameterFour.Reduction` | 0 | 2.3 | 2016 |
| 157 | `MathProofs.ErdosGyarfas.DiameterFour` | 0 | 1.7 | 1964 |
| — | `+Main` | 0 | 6.2 | 7034 |
| — | default target (`lake build`) | 0 | 11.3 | 1476 |

The default target's last lines:

```text
✔ [18539/18540] Built Mathproofs.MatrixExponent.Network:c.o (821ms)
✔ [18540/18540] Built mathproofs:exe (3.3s)
Build completed successfully (18540 jobs).
```

The build log also contains two kinds of message from other code:
- Lake's repository-wide hint that Mathlib "is designed for use with the module system", printed for every module that imports Mathlib.
- 2,717 further warning lines from 33 modules that master already contains: deprecations such as `if_pos` and `if_neg`, unused variables, and tactic linters. They are counted again each time Lake replays a module's stored messages.

None of these lines comes from the new files, which §9 compiles with warnings as errors.

## 9. Warnings as errors

Each file was elaborated again in the fresh tree, with warnings turned into errors:

```sh
cd <scratch>/fresh/lean
lake env lean -DwarningAsError=true MathProofs/ErdosGyarfas/DiameterFour/<M>.lean
```

| Module | Exit | Output |
|---|---:|---|
| `DiameterFour/Basic.lean` | 0 | none |
| `DiameterFour/NonBacktracking.lean` | 0 | none |
| `DiameterFour/RadiusThree.lean` | 0 | none |
| `DiameterFour/Layers.lean` | 0 | none |
| `DiameterFour/Statements.lean` | 0 | none |
| `DiameterFour/Reduction.lean` | 0 | none |
| `DiameterFour.lean` | 0 | none |

Any warning, including a linter warning, would have made the compile fail.

## 10. Forbidden-token scan

On the seven new files at `648fe57a5`:

```sh
cd lean
grep -nwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial|elab|syntax|run_cmd|initialize|debug" \
  MathProofs/ErdosGyarfas/DiameterFour.lean MathProofs/ErdosGyarfas/DiameterFour/*.lean
```

The output is empty and the exit code is 1, meaning no match. There is no `set_option` and no `decide` of any kind.

`RadiusThree.lean` defines two local tactic macros:
- `neq` closes a goal `x ≠ y` by an assumption, its symmetric form, an adjacency (`Adj.ne`), or two different distances to the hub (`Hyp.ne_of_dist` with `omega`);
- `nodup` unfolds `List.Nodup` with `simp only` and applies `neq` to each pair.

Eight definitions are `noncomputable` because they use `SimpleGraph.dist` or classical choice: `layer`, `ball`, `lab`, `jsel`, `qsel`, `other`, `nbPair` and `nbWalk`. None of this affects what the kernel checks.

## 11. `#print axioms` and the constant sweep

`AxiomAudit140.lean` (Appendix A) was compiled in the fresh tree:

```sh
cd <scratch>/fresh/lean
lake env lean <scratch>/audit/AxiomAudit140.lean
```

It exits 0. Its three `example`s type-check: each reduction has exactly the type of its implication between the statement propositions. The output is reproduced below in three parts.

**Statements, verbatim** (`#print` and `#check`):

```text
def MathProofs.ErdosGyarfas.DiameterFour.HasCycleOfLength.{u} : {V : Type u} → SimpleGraph V → ℕ → Prop :=
fun {V} G n => ∃ u c, c.IsCycle ∧ c.length = n
def MathProofs.ErdosGyarfas.DiameterFour.HasDyadicCycle.{u} : {V : Type u} → SimpleGraph V → Prop :=
fun {V} G => ∃ k, HasCycleOfLength G (2 ^ k)
def MathProofs.ErdosGyarfas.DiameterFour.DiamLE.{u} : {V : Type u} → SimpleGraph V → ℕ → Prop :=
fun {V} G d => G.Connected ∧ ∀ (u v : V), G.dist u v ≤ d
def MathProofs.ErdosGyarfas.DiameterFour.SingleHubTheorem.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h : V),
  DiamLE G 4 →
    3 < G.degree h →
      (∀ (v : V), v ≠ h → G.degree v = 3) →
        HasDyadicCycle G ∧ (40 < Fintype.card V → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8)
def MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourTheorem.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 → h ≠ k → G.degree h = 4 → G.degree k = 4 → (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → HasDyadicCycle G
def MathProofs.ErdosGyarfas.DiameterFour.MixedHubTheorem.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 →
    G.degree h = 4 →
      G.degree k = 5 →
        (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
          HasDyadicCycle G ∧ (40 < Fintype.card V → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8)
def MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitruOrder40.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] [Nonempty V] (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj],
  (∀ (v : V), 3 ≤ G.degree v) → Fintype.card V ≤ 40 → HasDyadicCycle G
def MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitruCubic48.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] [Nonempty V] (G : SimpleGraph V) [inst_2 : DecidableRel G.Adj],
  (∀ (v : V), G.degree v = 3) → Fintype.card V ≤ 48 → HasDyadicCycle G
def MathProofs.ErdosGyarfas.DiameterFour.SingleHubGap.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h : V),
  DiamLE G 4 →
    3 < G.degree h →
      (∀ (v : V), v ≠ h → G.degree v = 3) →
        (∃ x, G.dist h x = 4) → 41 ≤ Fintype.card V → Fintype.card V ≤ 46 → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8
def MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourGap.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 →
    h ≠ k →
      G.degree h = 4 →
        G.degree k = 4 →
          (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
            ¬G.Adj h k →
              Fintype.card V = 42 ∨ Fintype.card V = 44 ∨ Fintype.card V = 46 ∨ Fintype.card V = 48 → HasDyadicCycle G
def MathProofs.ErdosGyarfas.DiameterFour.MixedHubGap.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 →
    G.degree h = 4 →
      G.degree k = 5 →
        (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
          Fintype.card V = 41 ∨ Fintype.card V = 43 ∨ Fintype.card V = 45 ∨ Fintype.card V = 47 ∨ Fintype.card V = 49 →
            HasCycleOfLength G 4 ∨ HasCycleOfLength G 8
@radius_three : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h : V),
  G.Connected →
    (∀ (v : V), v ≠ h → G.degree v = 3) →
      0 < G.degree h → (∀ (v : V), G.dist h v ≤ 3) → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8
@diamLE_iff_ediam_le : ∀ {V : Type u_1} [Nonempty V] {G : SimpleGraph V} {d : ℕ}, DiamLE G d ↔ G.ediam ≤ ↑d
@card_le_moore : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj],
  G.Connected →
    ∀ {x : V},
      (∀ (v : V), G.dist x v ≤ 4) →
        (∀ (v : V), G.dist x v ≤ 2 → G.degree v = 3) →
          (∀ (v : V), G.dist x v = 3 → 3 ≤ G.degree v) → Fintype.card V ≤ 46 + ∑ u ∈ layer G x 3, (G.degree u - 3)
@card_le_46_of_far : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj],
  DiamLE G 4 → ∀ {h x : V}, G.dist h x = 4 → (∀ (v : V), v ≠ h → G.degree v = 3) → Fintype.card V ≤ 46
@card_le_48_of_two_degree_four : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj],
  DiamLE G 4 →
    ∀ {h k : V},
      h ≠ k → G.degree h = 4 → G.degree k = 4 → (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → Fintype.card V ≤ 48
@card_even_of_two_degree_four : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj]
  {h k : V},
  h ≠ k → G.degree h = 4 → G.degree k = 4 → (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → Fintype.card V % 2 = 0
@card_le_49_of_mixed : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj],
  DiamLE G 4 →
    ∀ {h k : V}, G.degree h = 4 → G.degree k = 5 → (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → Fintype.card V ≤ 49
@card_odd_of_mixed : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj] {h k : V},
  G.degree h = 4 → G.degree k = 5 → (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → Fintype.card V % 2 = 1
@degree_deleteEdges_eq_three : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj]
  {h k : V},
  G.Adj h k →
    G.degree h = 4 →
      G.degree k = 4 →
        (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
          ∀ [inst_2 : DecidableRel (G.deleteEdges {s(h, k)}).Adj] (v : V), (G.deleteEdges {s(h, k)}).degree v = 3
@exists_cycle : ∀ {α : Type u_1} {adj : α → α → Prop} {S : Finset α},
  (∀ (a b : α), adj a b → adj b a) →
    (∀ (a : α), ¬adj a a) →
      TwoRegularOn adj S →
        ∀ {s₀ s₁ : α},
          s₀ ∈ S →
            s₁ ∈ S →
              adj s₀ s₁ →
                ∃ L f,
                  3 ≤ L ∧
                    f 0 = s₀ ∧
                      f 1 = s₁ ∧
                        (∀ (i : ℕ), f i ∈ S) ∧
                          (∀ (i : ℕ), adj (f i) (f (i + 1))) ∧
                            (∀ (i : ℕ), f (i + 2) ≠ f i) ∧
                              (∀ (i : ℕ), ∀ x ∈ S, adj (f (i + 1)) x → x = f i ∨ x = f (i + 2)) ∧
                                (∀ (i : ℕ), f (i + L) = f i) ∧ ∀ (i j : ℕ), f i = f j ↔ i % L = j % L
```

**`#print axioms`, verbatim:**

```text
'MathProofs.ErdosGyarfas.DiameterFour.radius_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.singleHubTheorem_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.twoDegreeFourTheorem_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.mixedHubTheorem_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.diamLE_iff_ediam_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.card_le_moore' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.card_le_46_of_far' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.card_le_48_of_two_degree_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.card_le_49_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.card_even_of_two_degree_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.card_odd_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.degree_deleteEdges_eq_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.exists_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Sweep of every constant of the seven new modules.** It walks each module's constants and calls `Lean.collectAxioms` on each:

```text
MathProofs.ErdosGyarfas.DiameterFour.Basic: 35 constants (theorems 32, defs 3, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking: 57 constants (theorems 49, defs 8, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.RadiusThree: 437 constants (theorems 420, defs 14, axioms 0, opaques 0, other 3; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Layers: 35 constants (theorems 33, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Statements: 8 constants (theorems 0, defs 8, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Reduction: 53 constants (theorems 53, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour: 0 constants (theorems 0, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = []; non-standard = 0 []
total constants swept: 625
```

No constant depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. In particular none depends on `sorryAx`. There are no `axiom` declarations, no `opaque` constants, and no `unsafe` or `partial` definitions. The three "other" constants in `RadiusThree` are the structure `Hyp`'s inductive type, constructor and recursor.

## 12. `leanchecker` replay

`leanchecker` from the same toolchain re-checks each module's declarations with the kernel, against its imports. It was run once per module in the fresh tree, under a 12 GiB memory cap.

```sh
cd <scratch>/fresh/lean
systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 timeout 900 lake env bash -c \
  "PATH=$TC/bin:\$PATH LEAN_PATH=$TC/lib/lean:\$LEAN_PATH leanchecker <Module>"
```

| Module | Exit | Wall (s) | Max RSS (MiB) | Output |
|---|---:|---:|---:|---|
| `MathProofs.ErdosGyarfas.DiameterFour.Basic` | 0 | 2.58 | 1652 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking` | 0 | 2.48 | 1491 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.RadiusThree` | 0 | 3.22 | 1696 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Layers` | 0 | 2.52 | 1652 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Statements` | 0 | 2.44 | 1648 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Reduction` | 0 | 2.71 | 1694 | none |
| `MathProofs.ErdosGyarfas.DiameterFour` | 0 | 6.05 | 7560 | none |

As a negative control, `leanchecker MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist` fails as it should:

```text
uncaught exception: Could not find any oleans for: MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist
Command exited with non-zero status 1
wall=1.97 s maxrss=833696 KB
exit=1
```

## 13. CI

The workflow "Lean Action CI" runs `leanprover/lean-action@v1` (`lake build` in `lean/`) on every push and pull request.

| Head | Event | Run | Result | Created → updated (UTC) |
|---|---|---|---|---|
| `6d722ee8b` (PR head at the start) | push | 46224540171 | success | 2026-11-29 04:22:49 → 04:36:51 |
| `6d722ee8b` | pull_request | 46224543959 | success | 2026-11-29 04:22:51 → 04:42:01 |
| `bcbac04b5` (merge of master) | push | 48657543234 | success | 2026-12-10 21:59:55 → 22:30:18 |
| `bcbac04b5` | pull_request | 48657461733 | success | 2026-12-10 21:59:27 → 22:29:11 |
| `648fe57a5` (Lean) | push | 48669643855 | success | 2026-12-10 23:09:46 → 23:11:59 |
| `648fe57a5` | pull_request | 48669652763 | success | 2026-12-10 23:09:49 → 23:39:10 |

The logs of both runs on `648fe57a5` show all seven new modules being compiled, not restored from cache:
- run 48669643855 has, for example, `Built MathProofs.ErdosGyarfas.DiameterFour.RadiusThree (6.4s)`;
- run 48669652763 has `Built MathProofs.ErdosGyarfas.DiameterFour.RadiusThree (11s)`.

Both runs end with `Build completed successfully (18540 jobs)`, the job count of the fresh build in §8.

## 14. The dossier's replay (not Lean)

```sh
env LEAN=~/.elan/toolchains/leanprover--lean4---v4.27.0/bin/lean CXX=g++ \
  bash research/eg-diameter-four-hubs/replay.sh
```

It ran from 21:59:41Z to 22:01:36Z and **exited 0**. The script checks:
- every source manifest (`SHA256SUMS`);
- each rebuilt program's complete stdout: against `EXPECTED-SHA256`, or, for `n45`, byte for byte against `RUN.log` with `cmp`;
- the two `Deficit.lean` files, with Lean 4.27.0.

Every line reported `OK`.

The two `Deficit.lean` files printed only the standard axioms. Some of their theorems use only `[propext, Quot.sound]`.

`single-hub/RimSaturation.lean` was **not** compiled by the replay. The script compiles it only when `MATHLIB_DIR` points to a built Mathlib at the dossier's revision, `a3a10db0`. No such build exists on this machine: the five local Mathlib checkouts under `~/projects` and `~/lean-cache` are at other revisions. This lane installs nothing.

As a supplementary check, the file was compiled under master's pin instead: Lean 4.35.0 with Mathlib `56a00585`, in the fresh tree of §8, with `lake env lean RimSaturation.lean`. It exits 0 with no warnings and prints `'EGRim.no_exceptional_rim_hub' depends on axioms: [propext, Classical.choice, Quot.sound]`.

The final lines of the mixed-hub enumerations:

| Log | Final line |
|---|---|
| `RUN.log` (order 45) | `TOTAL patches=7 rows=110 nodes=74290 leaves=0 hits=0` |
| `N43-CANON0.log` | `TOTAL patches=0 rows=0 nodes=0 leaves=0 hits=0` |
| `N43-CANON1.log` | `TOTAL patches=212 rows=212 nodes=20644 leaves=0 hits=0` |
| `N43-CANON2.log` | `TOTAL patches=249 rows=261 nodes=721005 leaves=0 hits=0` |
| `N43-REGULAR.log` | `TOTAL patches=1274 rows=2224 nodes=293304 leaves=0 hits=0` |
| `N43-T0.log` | `TOTAL patches=25 rows=4856 nodes=303261 leaves=0 hits=0` |
| `N41-0.log` … `N41-3.log` | patches 6444, 19410, 0, 589; rows 10846, 22644, 0, 625; nodes 150982, 10044308, 0, 658343 |

The four order-41 shards sum to 26,443 patches, 34,115 rows and 10,853,633 nodes. These are the totals `N41-ENUMERATION.md` states.

**The two empty shards.** `N43-CANON0.log` and `N41-2.log` print the same single line, `TOTAL patches=0 rows=0 nodes=0 leaves=0 hits=0`, with sha256 `8dd4ef6f…`. An empty shard could mean a dead branch of the search, so this lane instrumented copies of both generators (Appendix B). Both shards do enumerate their bases, and the documented first-neighbour screening rejects every hub placement before a patch is counted.

- **`N43-CANON0`** covers the four classes of a horizontal edge in layer two, with 90 ordered hub placements each. Each placement is rejected for one of three reasons:
  - a hub lies within distance two of the anchored first neighbour;
  - a first neighbour far from both hubs has t = 0, which is the case `n43-t0.cpp` covers;
  - the C5/C6 budget is exceeded (`3·c5 + 2·c6 > 3 + t`). This happens only in class (4,6), where the anchored neighbour lies on the 5-cycle 1–4–6–2–0.
- **`N41-2`** is the case b3 = 2 with no horizontal edge: 48,960 placements. 32,640 are rejected by hub proximity and 16,320 by t = 0. This is the exclusion `N41-ENUMERATION.md` states: "these can be ruled out beforehand since t=3 and both horizons are absent, hence the anchored W neighbor must have t=0."

In both cases the instrumented program's stdout is byte-identical to the committed log.

## 15. Paper

`preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/` holds three files:
- `paper.tex`, sha256 `b1d63806007a6ae9fd9290ab58ef1921185057ee2dd581cc5ad620f5afd36665`;
- `paper.pdf`, sha256 `f2762bd603bd136d2043b1ead66f18330b8b93a19045acbf4e713da0ab17c7db`;
- a `README.md`.

The paper is new. The PR had no preprint.

```sh
cd preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026
SOURCE_DATE_EPOCH=1796860800 <tectonic> --only-cached --untrusted --keep-logs --outdir <dir> paper.tex
```

Tectonic 0.17.0 ran offline from its cached bundle, and the build exited 0. The captured stdout covers every TeX pass and contains no warning: no overfull or underfull box, and no undefined reference or citation. `paper.log` keeps only the last pass, so it was not used for this check.

The PDF has 8 pages, made by `xdvipdfmx`. All 20 fonts are embedded Latin Modern Type 1C subsets. A second build into a new directory gave a byte-identical PDF. Every page was rendered at 70 dpi with `pdftoppm` and inspected.

The paper claims exactly what Lean proves:
- the radius-three theorem (Theorem 3.1), with the full proof;
- the order bounds and parities (Theorem 4.1);
- the adjacent-hub reduction (Proposition 4.2);
- the three implications (Theorem 5.1).

It states S, T and M as Lean propositions, says in the abstract, the status table and §7 that they are not proved, and names the five unproved inputs. It makes no claim about the general conjecture and no priority claim.

`CONTENTS.md` lists the preprint under "Additional preprints". It marks the radius-three theorem **[PROVED]** and the headline **[REDUCED]**.

## 16. Observations for the coordinator

1. **Closing the headline** needs the five propositions of the gap table.
   - The written gap proofs could be formalized in a later tranche. There are six of them: S at 45 and 46, T at 46 and 48, M at 47 and 49. They are written arguments built on the rooted deficit count, and `Layers.lean` already provides the breadth-first counting.
   - The enumerations are much larger: 4,904 cases for S at orders 41–44, and up to 10.9 million recursive states for M at order 41. They would need a verified enumerator, or certificates the kernel can check.
   - Theorem 5.1 of Ducoffe–Dumitru is a SAT computation, and formalizing it is out of reach for a tranche. Replacing it inside these profiles would need a new argument or enumeration for every order up to 40.
2. **Dossier Lean files.** `Deficit.lean` (two copies) and `RimSaturation.lean` target Lean 4.27.0 and are not part of `lean/`. This lane checked `RimSaturation.lean` only under master's pin, not under the dossier's own (§14).
3. **The empty shards are sound** (§14, Appendix B). The dossier could say so in `N43-PROOF.md`, which describes shard 0 but not its empty result.
4. **The title.** The PR title says "exact". `D/README.md` explains that the main results are written proofs with exact C++17 replay, not end-to-end Lean. That is consistent with this verdict.

## 17. Files (sha256)

**Files this lane added or changed.**

| File | Change | sha256 |
|---|---|---|
| `lean/Mathproofs.lean` | modified (one import), in `648fe57a5` | `6d01d4b25d0dcb3728696e739f51daa41b464a346517968b1b144676fe1f32cb` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour.lean` | added, in `648fe57a5` | `0a20e4d36a8b4064d3924bbd29294980bf109baf8f3bcbbef84e1b72dcf5c76c` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Basic.lean` | added, in `648fe57a5` | `25057aa14ffa6b43809e87b81950b70c29d4ca00514318cb0cc0493cb6e7b30e` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/NonBacktracking.lean` | added, in `648fe57a5` | `a811e76f847d95032b8a0e1b236ce95bf5338c3bd2f463fc3dd565d8c4513a5c` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/RadiusThree.lean` | added, in `648fe57a5` | `7ffe621fd1fb6de335fd4f7e1d3f696cf49373e2c5ae7f9815d6a51f32526ddb` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Layers.lean` | added, in `648fe57a5` | `fa2924ee8a96070cfca880fbad11f5091c0149d1c8d3d358b456c3b796c2d629` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Statements.lean` | added, in `648fe57a5` | `d89624b91fae6ff55d2925f58e40cf8a27eeb4f67d675ecff71a7c2fe4538500` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Reduction.lean` | added, in `648fe57a5` | `2d21132d6667c7e7903266e6fc35934f120b022c9c36867b5780ba26fd7a69ea` |
| `lean/docs/erdos-gyarfas-diameter-four-hubs.md` | added, with this receipt | `474f3a8f6e2ca669402b73d58eeae0ac177ce8e4636b5a528b1333084f426c31` |
| `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.tex` | added, with this receipt | `b1d63806007a6ae9fd9290ab58ef1921185057ee2dd581cc5ad620f5afd36665` |
| `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.pdf` | added, with this receipt | `f2762bd603bd136d2043b1ead66f18330b8b93a19045acbf4e713da0ab17c7db` |
| `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/README.md` | added, with this receipt | `b4f189bf5bb7519dcda68ce08c8ad9bac40c5c833b66cae411dbfc789010ebd1` |
| `CONTENTS.md` | modified (one entry and one header mention), with this receipt | `21883febe8eca53669e6be2466153f7aa7f680cba52eb35e434943954e374de3` |

**The dossier, unchanged since `6d722ee8b`** (`sha256sum`, run from the repository root):

```text
9ef3f05f8bb2955115e39c316a269a12cf854cab39a1e27c6937fd33dcd1e31f  research/eg-diameter-four-hubs/README.md
b2a0f08619be1f1a746dc8d3f923f8a27c2b0f5a53ccc1039e935a3c50b4e705  research/eg-diameter-four-hubs/mixed-hubs/EXPECTED-SHA256
e781de71049179788f097149e55359af8f44de2c7697e4735a796ff122989e97  research/eg-diameter-four-hubs/mixed-hubs/N41-ENUMERATION.md
c35e02dd429ac214cf85d933780f792e2fda7db1e5c8329b4f9c1dc07f5e9ba8  research/eg-diameter-four-hubs/mixed-hubs/N43-PROOF.md
d79afe7f0802a6ed38e74f694a9740117178cfeeb8454816af178756e738a69f  research/eg-diameter-four-hubs/mixed-hubs/PROOF.md
f40da58a3777b8be1c8f9fefd55d8b76e03367426197720ac4de612369b13f8d  research/eg-diameter-four-hubs/mixed-hubs/RUN.log
9e95e1ea7e6e6f5076799b122eefc3d9c4bdad9a0776a62afa969c591884bbbe  research/eg-diameter-four-hubs/mixed-hubs/SHA256SUMS
75848d82ae9931258b4348c8132ea7117f3d0851d39f07e1acbfbc59409f3b83  research/eg-diameter-four-hubs/mixed-hubs/n41-final.cpp
bdb8f0dd246089e67a3749056c28813365d7a3315d9be4fd55e9ce78c0abe2eb  research/eg-diameter-four-hubs/mixed-hubs/n43-irregular-canon.cpp
1d96b2c62ddc6791eec61d64418c293c187181d471054143582f506e11c70b43  research/eg-diameter-four-hubs/mixed-hubs/n43-regular.cpp
3a5334cfbfcfe0b0f5ac7bb27c24d0c0b99beca646c9198f79682d7c31c8d92a  research/eg-diameter-four-hubs/mixed-hubs/n43-t0.cpp
f2db35684a3f347471e6fbe01cf235d05c8bd7e4ab040b274f17ce8242b09fd9  research/eg-diameter-four-hubs/mixed-hubs/n45.cpp
2579f015e386c7025c77f2050de4faff65eea656e9570451d91d7ae382dc360c  research/eg-diameter-four-hubs/mixed-hubs/replay.sh
c3ec09da3eb447b87f8308f9f79687473a52ba4df9d3abb3d3d43e96d03d56bb  research/eg-diameter-four-hubs/replay.sh
b51b34e68aee8e4dde67d5e8a61788229d015238f1ab2c8542b2936eff680dd6  research/eg-diameter-four-hubs/single-hub/41.cpp
b61240a3f44c490a4d8dfda29e5072d15f0f6ddb0a7350912e35c9c2e3ab590c  research/eg-diameter-four-hubs/single-hub/42.cpp
8048f21ba5553fb0976066bb7c43b96111d661e7473346b06487790804aaaee8  research/eg-diameter-four-hubs/single-hub/44.cpp
e55feabaff9bbd52d928af41a425b1688a44b45b522dc256a62189c6e198513a  research/eg-diameter-four-hubs/single-hub/Deficit.lean
151477423a31cb50dd0ecdf40a9dabb8134bec3d5cf27ea9d7ecc04c95b34124  research/eg-diameter-four-hubs/single-hub/EXPECTED-SHA256
87db5eb1b047ebede0c7462a1ae0473a334ca8f4d2fe7af7b15aae66c9451a71  research/eg-diameter-four-hubs/single-hub/MATHLIB-REVISION.txt
55988197354300db67c7fef8df155d6ff915adb3bd50f74633cf5364f46e0ff5  research/eg-diameter-four-hubs/single-hub/PROOF.md
f7494b69a02c33aeedd5c49b1c2679b15ec9e6322e2b67d661680818cbf9d53a  research/eg-diameter-four-hubs/single-hub/RADIUS-THREE.md
6a44631f839d7cd4c89b6797e2543479aa4af4cdff3bb89c41d586bbec5ee40f  research/eg-diameter-four-hubs/single-hub/README.md
7b72436f7619af1b4aed2e5fadbfb9c318119b59cfc944a769bb7eb3c4fd8da8  research/eg-diameter-four-hubs/single-hub/RimSaturation.lean
30bfe2841ff5276701ac1c53204dc6f8ec6db58214c790c0bdf1584df375c085  research/eg-diameter-four-hubs/single-hub/SHA256SUMS
ecf3c06d58753519d5b62249d385794a18c291480d307e832f85705b9b09824a  research/eg-diameter-four-hubs/single-hub/odd.cpp
8289e1e0ba834c9a5f85a3b0d823fed3ff147076beb7187619471e4da89178e0  research/eg-diameter-four-hubs/single-hub/replay.sh
7676ee2315199aa7f84176f13dca6ae1356c2dd896763c6cacd59150d58613f4  research/eg-diameter-four-hubs/two-degree-four/Deficit.lean
255909b8462ffbc552d9d48580062019dc5511f44d38e16f14fd2158adc66c0f  research/eg-diameter-four-hubs/two-degree-four/EXPECTED-SHA256
aba5acde074a7e1e9da554e9aec8a8ce4834c21a1af0c29436118963f04d41d5  research/eg-diameter-four-hubs/two-degree-four/N42-N44-PROOF.md
550aa6b76ceb5f98f1b97cc7db855c0ca2bcb89b88d14a6db4f633ab52e90951  research/eg-diameter-four-hubs/two-degree-four/N46-PROOF.md
acaa7307f461bb66ec5168c45eaaf32805dd5ed4e62d05618cdd9b48d588833c  research/eg-diameter-four-hubs/two-degree-four/README.md
eb0ffec3758ad2d94517f33fb26dc7fd7db39ad6e5f2e711b7b54015f2264d29  research/eg-diameter-four-hubs/two-degree-four/SHA256SUMS
6ef9d65b6d513cbc1374509e35bd7ab25ee55e44022250e5fd6d56b535204371  research/eg-diameter-four-hubs/two-degree-four/n42-not0.cpp
4eb3a02702f20a52640546a2b30b36a25bf5641e390d0d9dfbe8ea1df38d245c  research/eg-diameter-four-hubs/two-degree-four/n42-t0.cpp
192d053bc40855847554e250d3c1b8084ce5c66098025c3aeed1c7b43c315eca  research/eg-diameter-four-hubs/two-degree-four/n44-not0.cpp
63b998c7f69e98df5179886f49686488043b15bc5e5e204babf2d3af188d46c9  research/eg-diameter-four-hubs/two-degree-four/n44-t0.cpp
67e350a733e30c63d2b70dcfdac101927e7fc84b0b2323891b12b42b2ee383c4  research/eg-diameter-four-hubs/two-degree-four/replay.sh
```

## Appendix A. `AxiomAudit140.lean`

This file is not part of the PR. It was compiled with `lake env lean` in the fresh build tree (§11). Its sha256 is `e16b18f815eeca729f9ea122ecb029713cccea736141a8842a588bd77988e90d`.

```lean
import MathProofs.ErdosGyarfas.DiameterFour

/-! Verification-lane audit for PR #140 (not part of the PR). -/

open Lean Elab Command
open MathProofs.ErdosGyarfas.DiameterFour

-- The proved reductions inhabit the statement propositions verbatim.
example : DucoffeDumitruOrder40.{0} → SingleHubGap.{0} → SingleHubTheorem.{0} :=
  singleHubTheorem_of
example : DucoffeDumitruOrder40.{0} → DucoffeDumitruCubic48.{0} → TwoDegreeFourGap.{0} →
    TwoDegreeFourTheorem.{0} := twoDegreeFourTheorem_of
example : DucoffeDumitruOrder40.{0} → MixedHubGap.{0} → MixedHubTheorem.{0} :=
  mixedHubTheorem_of

#print HasCycleOfLength
#print HasDyadicCycle
#print DiamLE
#print SingleHubTheorem
#print TwoDegreeFourTheorem
#print MixedHubTheorem
#print DucoffeDumitruOrder40
#print DucoffeDumitruCubic48
#print SingleHubGap
#print TwoDegreeFourGap
#print MixedHubGap
#check @radius_three
#check @diamLE_iff_ediam_le
#check @card_le_moore
#check @card_le_46_of_far
#check @card_le_48_of_two_degree_four
#check @card_even_of_two_degree_four
#check @card_le_49_of_mixed
#check @card_odd_of_mixed
#check @degree_deleteEdges_eq_three
#check @exists_cycle
#print axioms radius_three
#print axioms singleHubTheorem_of
#print axioms twoDegreeFourTheorem_of
#print axioms mixedHubTheorem_of
#print axioms diamLE_iff_ediam_le
#print axioms card_le_moore
#print axioms card_le_46_of_far
#print axioms card_le_48_of_two_degree_four
#print axioms card_le_49_of_mixed
#print axioms card_even_of_two_degree_four
#print axioms card_odd_of_mixed
#print axioms degree_deleteEdges_eq_three
#print axioms exists_cycle

run_cmd do
  let env ← getEnv
  let mods : List Name := [`MathProofs.ErdosGyarfas.DiameterFour.Basic,
    `MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking,
    `MathProofs.ErdosGyarfas.DiameterFour.RadiusThree,
    `MathProofs.ErdosGyarfas.DiameterFour.Layers,
    `MathProofs.ErdosGyarfas.DiameterFour.Statements,
    `MathProofs.ErdosGyarfas.DiameterFour.Reduction,
    `MathProofs.ErdosGyarfas.DiameterFour]
  let mut total : Nat := 0
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError m!"module {modName} not found"
    let consts : Array Name := (env.header.moduleData[idx.toNat]!).constNames
    let mut nThm : Nat := 0
    let mut nDef : Nat := 0
    let mut nAx : Nat := 0
    let mut nOpq : Nat := 0
    let mut nOther : Nat := 0
    let mut nUnsafe : Nat := 0
    let mut nPartial : Nat := 0
    let mut union : NameSet := {}
    let mut bad : Array Name := #[]
    for c in consts do
      let some ci := env.find? c | continue
      match ci with
      | .thmInfo _ => nThm := nThm + 1
      | .defnInfo d =>
        nDef := nDef + 1
        if d.safety == .unsafe then nUnsafe := nUnsafe + 1
        if d.safety == .partial then nPartial := nPartial + 1
      | .axiomInfo _ => nAx := nAx + 1
      | .opaqueInfo _ => nOpq := nOpq + 1
      | _ => nOther := nOther + 1
      let axs : Array Name ← Lean.collectAxioms c
      for a in axs do
        union := union.insert a
        if !([`propext, `Classical.choice, `Quot.sound].contains a) then
          bad := bad.push c
    total := total + consts.size
    logInfo m!"{modName}: {consts.size} constants (theorems {nThm}, defs {nDef}, axioms {nAx}, opaques {nOpq}, other {nOther}; unsafe {nUnsafe}, partial {nPartial}); axiom union = {union.toList}; non-standard = {bad.size} {bad.toList}"
  logInfo m!"total constants swept: {total}"
```

## Appendix B. Instrumentation of the two empty shards

The copies live in `<scratch>/instr/` and are not part of the PR. Each patch only adds counters. It inserts no logic, and it asserts that every replaced line occurs exactly once.

The compiler is g++ 13.3.0 (Ubuntu 13.3.0-6ubuntu2~24.04.1).

The counters mean the following:
- `runs` counts calls of `run`, one for each ordered placement of the two hubs in layer three.
- `near1` counts placements with a hub within distance two of the anchored first neighbour, vertex 1.
- `near23` is the same count for vertices 2 and 3; only the order-41 generator has it.
- `t0` counts placements where some first neighbour at distance at least three from both hubs has t = 0.
- `budget` counts placements that fail the C5/C6 budget.
- `pass` counts placements that reach the patch counter.

### B.1 `n43-irregular-canon.cpp`, shard 0

```diff
--- D/mixed-hubs/n43-irregular-canon.cpp
+++ n43-canon-instr.cpp
@@ -21,0 +22,2 @@
+long long C_run=0,C_invalid=0,C_near1=0,C_t0=0,C_budget=0,C_pass=0,C_addfail=0;
+#define REPORT(a,b) do{fprintf(stderr,"class %d-%d addfail=%lld runs=%lld invalid=%lld near1=%lld t0=%lld budget=%lld pass=%lld\n",a,b,C_addfail,C_run,C_invalid,C_near1,C_t0,C_budget,C_pass);C_run=C_invalid=C_near1=C_t0=C_budget=C_pass=C_addfail=0;}while(0)
@@ -134 +136 @@
- A=pre;base=off;nr=N-base;
+ C_run++;A=pre;base=off;nr=N-base;
@@ -187,2 +189,2 @@
-  if(h4==h5||!valid[h4][h5])continue;
-  if(min(d[1][h4],d[1][h5])<3)continue;
+  if(h4==h5||!valid[h4][h5]){C_invalid++;continue;}
+  if(min(d[1][h4],d[1][h5])<3){C_near1++;continue;}
@@ -192 +194 @@
-   if(!t){ok=false;break;}
+   if(!t){C_t0++;ok=false;break;}
@@ -200 +202 @@
-   if(3*c5+2*c6>3+t){ok=false;break;}
+   if(3*c5+2*c6>3+t){C_budget++;ok=false;break;}
@@ -202,0 +205 @@
+  C_pass++;
@@ -242 +245 @@
-  if(horiz&&!addcheck(aa,bb))return;
+  if(horiz&&!addcheck(aa,bb)){C_addfail++;return;}
@@ -272 +275 @@
- if(argc==1||atoi(argv[1])==0)for(auto [a,b]:E{{4,5},{6,7},{4,6},{6,8}})go(a,b,true);
+ if(argc==1||atoi(argv[1])==0)for(auto [a,b]:E{{4,5},{6,7},{4,6},{6,8}}){go(a,b,true);REPORT(a,b);}
```

```sh
g++ -O3 -std=c++17 n43-canon-instr.cpp -o n43-canon-instr
./n43-canon-instr 0 > out-n43-0.txt 2> err-n43-0.txt
```

The run exits 0. Its stdout is `TOTAL patches=0 rows=0 nodes=0 leaves=0 hits=0`, with sha256 `8dd4ef6f836da5bfbc65871a100a4bb295df22161a86c523b4ca68e41504f56e`. That is the digest `EXPECTED-SHA256` records for `N43-CANON0.log`. The stderr reads:

```text
class 4-5 addfail=0 runs=90 invalid=0 near1=34 t0=56 budget=0 pass=0
class 6-7 addfail=0 runs=90 invalid=0 near1=60 t0=30 budget=0 pass=0
class 4-6 addfail=0 runs=90 invalid=0 near1=48 t0=30 budget=12 pass=0
class 6-8 addfail=0 runs=90 invalid=0 near1=60 t0=30 budget=0 pass=0
```

### B.2 `n41-final.cpp`, shard 2

```diff
--- D/mixed-hubs/n41-final.cpp
+++ n41-instr.cpp
@@ -21,0 +22 @@
+long long C_run=0,C_invalid=0,C_near1=0,C_near23=0,C_t0=0,C_budget=0,C_pass=0;
@@ -134 +135 @@
- A=pre;base=off;nr=N-base;
+ C_run++;A=pre;base=off;nr=N-base;
@@ -187,3 +188,3 @@
-  if(h4==h5||!valid[h4][h5])continue;
-  if(min(d[1][h4],d[1][h5])<3)continue;
-  if(H4<0&&H5<0&&(min(d[2][h4],d[2][h5])<3||min(d[3][h4],d[3][h5])<3))continue;
+  if(h4==h5||!valid[h4][h5]){C_invalid++;continue;}
+  if(min(d[1][h4],d[1][h5])<3){C_near1++;continue;}
+  if(H4<0&&H5<0&&(min(d[2][h4],d[2][h5])<3||min(d[3][h4],d[3][h5])<3)){C_near23++;continue;}
@@ -193 +194 @@
-   if((H4>=0||H5>=0)&&!t){ok=false;break;}
+   if((H4>=0||H5>=0)&&!t){C_t0++;ok=false;break;}
@@ -202 +203 @@
-   if(3*c5>5+t || c6/2>K*(K+1)/2){ok=false;break;}
+   if(3*c5>5+t || c6/2>K*(K+1)/2){C_budget++;ok=false;break;}
@@ -204,0 +206 @@
+  C_pass++;
@@ -362,0 +365 @@
+ fprintf(stderr,"runs=%lld invalid=%lld near1=%lld near23=%lld t0=%lld budget=%lld pass=%lld\n",C_run,C_invalid,C_near1,C_near23,C_t0,C_budget,C_pass);
```

```sh
g++ -O3 -std=c++17 n41-instr.cpp -o n41-instr
./n41-instr 2 > out-n41-2.txt 2> err-n41-2.txt
```

The run exits 0 in 4.5 s. Its stdout has the same sha256, `8dd4ef6f…`, which is the digest recorded for `N41-2.log`. The stderr reads:

```text
runs=48960 invalid=0 near1=32640 near23=0 t0=16320 budget=0 pass=0
wall=4.49 s
```
