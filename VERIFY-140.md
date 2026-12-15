# PR #140: verification receipt

> **PASS — [Tranche 12 verification](#xiii7-completion-on-bakkie-15-december-2026).**
> Lean proves all three diameter-four claims at every order, with no remaining
> external hypothesis. It also proves the general minimum-degree-three result
> through order 38. General orders 39 and 40 remain separate.
>
> The fresh strict build and axiom sweep cover 23,340 modules and 1,047,069
> declarations. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
> The [36-page preprint](preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.pdf)
> is unchanged. [Part XIII](#part-xiii--tranche-12-general-graphs-through-order-38)
> gives the mathematical scope and certificate counts.

**Historical receipts follow.** Earlier verdicts apply to the revisions named there.

> **Part II** (at the end) records a second formalization tranche, math-formalize-140. It proves the dossier's written gap proofs and narrows the gap below to four restrictions of Theorem 5.1 and three residual propositions. The headline verdict is still PARTIAL.

> **Part III** (at the end) records a third formalization tranche, math-formalize2-140. It proves order 44 in T in Lean, with certificates that the kernel checks, so T's residual proposition narrows to order 42. The headline verdict is still PARTIAL.

> **Part IV** (at the end) records a fourth formalization tranche, math-formalize3-140. It integrates the preserved WIP and proves order 44 in S in Lean, with kernel-checked certificates, so S's residual proposition narrows to orders 41–43. The headline verdict is still PARTIAL.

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

---

# Part II: second formalization tranche (math-formalize-140)

**Verdict: PARTIAL (headline).** S, T and M are still not Lean theorems. This tranche formalizes all six of the dossier's written gap proofs: S at orders 45 and 46, T at 46 and 48, and M at 47 and 49. It also reduces the use of Ducoffe–Dumitru Theorem 5.1 to its restrictions to the three profiles. The headline now rests on two kinds of unproved input:
- Theorem 5.1, only through four restrictions. Each restriction is proved from Theorem 5.1 and states it only for the graphs the reduction applies it to.
- Three residual propositions: exactly the cases the dossier settles only by C++17 enumeration. These are S at orders 41–44, T at 42 and 44, and M at 41, 43 and 45.

No statement of Part I was changed or weakened (§II.3).

| Bar item | Result |
|---|---|
| Headline S/T/M unconditional | **Not met.** Proved from the restrictions of Theorem 5.1 and the three residual propositions (§II.1). |
| Headline and prior hypotheses not weakened | **Met.** The eight propositions of Part I are byte-identical. Part I's three reductions are still proved with unchanged statements (§II.3). |
| Largest proved increment | The rooted deficit identity, derived from the graph. Order bounds with no unproved input: with no C4 and no C8 the order is at most 44 in S, and in T with nonadjacent hubs; with no C8 it is at most 45 in M. T never has order 48 and M never 49, with no cycle hypothesis at all. The headline from the restrictions and the residual propositions (§II.2). |
| Fresh build, pinned toolchain, empty build directory | **Met.** 236 modules one at a time, then `+Main`, then the default target. All 238 invocations exit 0, from an empty build directory (§II.5). |
| No `sorry`, `admit` or `native_decide` | None in the 13 files, and no `decide` of any kind (§II.7) |
| `#print axioms` | Only `propext`, `Classical.choice` and `Quot.sound`, for all 1,140 constants of the 13 modules (§II.8) |
| `leanchecker` replay | All 13 modules pass. The binary passes the 12 leaf modules. On the umbrella name it replays all 13 modules in parallel and hit the 12 GiB cap, so the umbrella was replayed by the binary's own function instead (§II.9). |
| CI | Green on the Lean commit `e14089979`, push and pull_request. Both logs compile all 13 modules (§II.10). |
| Paper PDF | `paper.pdf`: 14 pages, sha256 `2c504ad9…` (§II.11) |

**Run details**
- Lane: math-formalize-140, on nibbles, 2026-12-10 (the last runs are dated 2026-12-11 UTC). It works in the worktree of Part I, on a detached head.
- Start: PR head `f43f0c3b7f2c5b5177fdb01c8420315fc1420813` (Part I). Master was still `07cd3e281292b9e13387a5982d4298a4bdfb8d5c`, an ancestor of the PR head, so no merge was needed (`git merge-base --is-ancestor 07cd3e281 HEAD`, exit 0). It was re-checked before the receipt commit (`git ls-remote origin refs/heads/master`).
- Lean commit: **`e1408997951963f1eb89d0c7bc6bc21cc88d6d4e`**, "Prove the diameter-four hub gap cases at the top orders in Lean". It adds six modules and changes four files (2,015 insertions, 53 deletions).
- Receipt, paper and documentation commit: the commit that adds this Part II. It changes no Lean file.
- The lane changed no file of the dossier:
  - `git diff f43f0c3b7 e14089979 -- research/eg-diameter-four-hubs` is empty;
  - the receipt commit touches no dossier file;
  - all 38 dossier files still match the sha256 list of §17 (`sha256sum -c`, exit 0).
- Builds ran one at a time. Free disk stayed above 480 GB, well over the 100 GB floor.

## II.1 The exact remaining gap

Lean proves, in `Residual.lean`:
- `singleHubTheorem_of_small_residual : SingleHubSmall → SingleHubResidualGap → SingleHubTheorem`
- `twoDegreeFourTheorem_of_small_residual : TwoDegreeFourSmall → TwoDegreeFourAdjacent → TwoDegreeFourResidualGap → TwoDegreeFourTheorem`
- `mixedHubTheorem_of_small_residual : MixedHubSmall → MixedHubResidualGap → MixedHubTheorem`

`Reduction.lean` also proves the restrictions from Theorem 5.1:
- `singleHubSmall_of`, `twoDegreeFourSmall_of`, `mixedHubSmall_of : DucoffeDumitruOrder40 → …`
- `twoDegreeFourAdjacent_of : DucoffeDumitruCubic48 → TwoDegreeFourAdjacent`

Hence also `singleHubTheorem_of_residual : DucoffeDumitruOrder40 → SingleHubResidualGap → SingleHubTheorem`, and likewise for T (with `DucoffeDumitruCubic48`) and M.

| Unproved input | Content | Settled outside Lean by |
|---|---|---|
| `SingleHubSmall` | Claim S's hypotheses, a vertex at distance four from the hub, and n ≤ 40 imply a dyadic cycle. | Theorem 5.1(1), of which it is a special case (`singleHubSmall_of`) |
| `TwoDegreeFourSmall` | Claim T's hypotheses, nonadjacent hubs, and n ≤ 40 imply a dyadic cycle. | Theorem 5.1(1) (`twoDegreeFourSmall_of`) |
| `TwoDegreeFourAdjacent` | Claim T's hypotheses and adjacent hubs imply a dyadic cycle. | Theorem 5.1(3), after deleting the hub edge (`twoDegreeFourAdjacent_of`) |
| `MixedHubSmall` | Claim M's hypotheses and n ≤ 40 imply a dyadic cycle. | Theorem 5.1(1) (`mixedHubSmall_of`) |
| `SingleHubResidualGap` | `SingleHubGap` at 41 ≤ n ≤ 44 | `single-hub/PROOF.md`: C++ enumeration of 4,904 rooted chart cases |
| `TwoDegreeFourResidualGap` | `TwoDegreeFourGap` at n ∈ {42, 44} | `two-degree-four/N42-N44-PROOF.md`: C++ enumeration of 1,289 cases |
| `MixedHubResidualGap` | `MixedHubGap` at n ∈ {41, 43, 45} | `mixed-hubs/PROOF.md` (45), `N43-PROOF.md` (43), `N41-ENUMERATION.md` (41): C++ enumerations (sizes in Part I §14) |

Compared with Part I, the five unproved propositions shrink as follows:
- `DucoffeDumitruOrder40` and `DucoffeDumitruCubic48` are needed only through their four restrictions;
- `SingleHubGap` (41–46) shrinks to 41–44;
- `TwoDegreeFourGap` (42, 44, 46, 48) shrinks to 42, 44;
- `MixedHubGap` (41–49 odd) shrinks to 41, 43, 45.

Each old gap proposition is proved from its residual part (`singleHubGap_of_residual`, `twoDegreeFourGap_of_residual`, `mixedHubGap_of_residual`).

**Why the residual cases stay open in this tranche.** The dossier has no written proof of them; it settles them only by search. The search covers 4,904 chart cases for S and 1,289 for T. For M at order 41 it reaches up to 10.9 million recursive states (Part I §14). At these orders (n ≤ 45) the deficit identity forces a positive weighted deficit sum, 46 + t − n > 0, at every root: for example, 2 at every far root at S order 44. So the rooted tree is not rigid, and the dossier enumerates the possible charts. Formalizing that search would need a verified enumerator or certificates the kernel can check without `native_decide`. Neither was built in this tranche.

## II.2 What is new in Lean

| Module | Lines | Content |
|---|---:|---|
| `Deficit.lean` (new) | 327 | `nbrAt`, `horiz`, `surplus`; the layer equations by double counting (`sum_card_filter_adj_comm`, `sum_nbrAt_comm`, `card_layer_add_surplus`, `sum_degree_layer`); **`deficit_identity`**; what small deficits imply about edges inside a layer and about parents |
| `Rooted.lean` (new) | 383 | Paths at a root with small deficits: `dist_ne_three`, `eq_of_dist_le_two`, `no_hexagon`, `exists_cone`, `eq_of_cone`, `exists_cone_nbr`, `eq_of_dist_three`, `exists_nbr_four_four`, `false_of_same_cone`; facts about cubic vertices; the tactic macros `neq_at` and `nodup_by` |
| `SingleHubFar.lean` (new) | 375 | **`SingleHubFar.card_le_44`**: S with a far vertex, no C4 and no C8 has order at most 44 (orders 45 and 46) |
| `TwoHubs.lean` (new) | 256 | W-roots; **`false_of_top_order`** (order `46 + excess` is impossible, no cycle hypothesis: T at 48, M at 49); **`false_of_sub_two`** (order `44 + excess`); **`false_of_mixed_47`** |
| `TwoDegreeFour46.lean` (new) | 341 | **`TwoDegreeFour46.false_of_46`**: T with nonadjacent hubs, no C4 and no C8 does not have order 46 |
| `Residual.lean` (new) | 145 | `card_le_44_of_single_hub`, `card_le_44_of_two_degree_four`, `card_le_45_of_mixed`; the gap propositions from their residual parts; the headline from the residual parts |
| `Statements.lean` | 178 | Adds `SingleHubSmall`, `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent`, `MixedHubSmall` and the three residual propositions |
| `Reduction.lean` | 241 | Adds the four restrictions from Theorem 5.1 and `*Theorem_of_small`. The Part I theorems become one-line corollaries with unchanged statements. |
| `Layers.lean` | 221 | Receives `sum_excess_two` and `min_degree_of_two_hubs`, moved verbatim from `Reduction.lean` (same names) |
| `DiameterFour.lean` | 36 | Imports `Residual`; module list |

The arguments follow the dossier's written proofs: the deficit count, the saturation bound on the hub degree, cones and forks, and the closing C8s. In three places they are rearranged into local arguments at a root:
- S: the rim-saturation count becomes the cone argument of `Hyp.no_far_rim_nbr`.
- T at 48 and M at 49: the dossier finds a W-neighbour by counting the boundary of W. Here it comes from unique grandparents (`exists_nbr_far_from_hubs`).
- T at 46 and M at 47: the dossier's final case analysis at a W-root with two W-neighbours is replaced by `false_of_sub_two`. That lemma needs one W-neighbour and the single-edge bound `eq_of_dist_three`.

The paper (§§5–7) gives the proofs.

## II.3 Statement fidelity

**Part I statements unchanged.** The source text of each definition (from `def` to the next blank line) is byte-identical at `f43f0c3b7` and `e14089979`. These are the first 16 hex digits of the sha256 of that text:

| Definition | `f43f0c3b7` | `e14089979` |
|---|---|---|
| `SingleHubTheorem` | `c76562d9b2011743` | `c76562d9b2011743` |
| `TwoDegreeFourTheorem` | `c0045f756e90999a` | `c0045f756e90999a` |
| `MixedHubTheorem` | `17affdc4189ce2fe` | `17affdc4189ce2fe` |
| `DucoffeDumitruOrder40` | `44bd7cf8ae98f473` | `44bd7cf8ae98f473` |
| `DucoffeDumitruCubic48` | `7feb7c3c230e925c` | `7feb7c3c230e925c` |
| `SingleHubGap` | `8da3f5aaf6357dcf` | `8da3f5aaf6357dcf` |
| `TwoDegreeFourGap` | `2ae61d3394f0590e` | `2ae61d3394f0590e` |
| `MixedHubGap` | `20f59d49f6f26eaf` | `20f59d49f6f26eaf` |

`git diff f43f0c3b7 e14089979 -- …/Statements.lean` removes only module-doc and section-header lines. The Part I audit (Appendix A) was rerun on the fresh tree of this tranche (§II.8). Its `example`s still typecheck, so `singleHubTheorem_of`, `twoDegreeFourTheorem_of` and `mixedHubTheorem_of` inhabit the same propositions as before. Its `#print` output for the eleven Part I definitions is identical to Part I's.

**New statements.**
- Each restriction is the corresponding claim's hypotheses, plus the case condition under which the reduction invokes Theorem 5.1, with conclusion `HasDyadicCycle G`:
  - `SingleHubSmall`: a vertex at distance four from the hub, and `card ≤ 40`;
  - `TwoDegreeFourSmall`: `¬ G.Adj h k` and `card ≤ 40`;
  - `TwoDegreeFourAdjacent`: `G.Adj h k`;
  - `MixedHubSmall`: `card ≤ 40`.

  Lean proves each from Theorem 5.1 (§II.1). They are therefore no stronger than Part I's hypotheses, and they apply only to the graphs the reduction needs.
- Each residual proposition has the same hypotheses and conclusion as its gap proposition, with the order condition narrowed:
  - `41 ≤ card ≤ 44` instead of `≤ 46`;
  - `card = 42 ∨ card = 44`;
  - `card = 41 ∨ card = 43 ∨ card = 45`.

  The audit prints them (§II.8).

**Theorem 5.1 transcription, re-checked.** The source of arXiv:2609.28594v1, `main_3.tex` (sha256 `2ad56cd1ea70bbb4ac0e7b9c8672d6af8f5f5ad7f465652dbe97891061306b88`, the file Part I used), lines 544–553:

```tex
\begin{mytheorem}\label{thm:verification}
Let $G$ be a graph of order $n$ and minimum degree at least three, such that at least
one of the following conditions holds:
\begin{enumerate}
    \item $n \leq 40$;
    \item $G$ is bipartite and $n \leq 66$;
    \item $G$ is cubic and $n \leq 48$.
\end{enumerate}
Then $G$ contains a cycle whose length is a power of two.
\end{mytheorem}
```

`DucoffeDumitruOrder40` is part (1): `∀ V [Fintype V] [Nonempty V] G, (∀ v, 3 ≤ G.degree v) → Fintype.card V ≤ 40 → HasDyadicCycle G`. `DucoffeDumitruCubic48` is part (3), with `∀ v, G.degree v = 3` and `card ≤ 48`. "A cycle whose length is a power of two" is `HasDyadicCycle`, a Mathlib `IsCycle` walk of length `2 ^ k`. These match Part I §5 word for word and are unchanged (table above). The paper's Theorem 1.1 is the same text.

## II.4 Commands

All Lean commands were run from `lean/` with `PATH=$HOME/.elan/bin:$PATH` (toolchain `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`).

| Step | Command | Exit |
|---|---|---:|
| Worktree build | `lake build MathProofs.ErdosGyarfas.DiameterFour` | 0 (1289 jobs) |
| Warnings as errors, worktree (each of the 13 files) | `lake env lean -DwarningAsError=true MathProofs/ErdosGyarfas/DiameterFour/<M>.lean` | 0, no output |
| Fresh export | `git archive e14089979 lean \| tar -x -C <scratch>/fresh2` | 0 |
| Fresh build | `<scratch>/fresh_seq_build2.sh` (§II.5) | 0 (all 238 invocations) |
| Fresh checks | `<scratch>/fresh_checks2.sh` (§§II.6, II.8, II.9) | 0 for every check, except the umbrella `leanchecker` run (143) and its negative control (1, as intended) (§II.9) |
| Exact kernel replay | `lake env lean <scratch>/lc1/CheckAll.lean` (§II.9, Appendix D) | 0 |
| Exact replay, negative control | `lake env lean <scratch>/lc1/CheckMissing.lean` | 1, as intended |
| Forbidden tokens | `grep -n -w -- <token> <13 files>`, then the two scans of §II.7 | 0 hits (§II.7) |
| Dossier hashes | `sha256sum -c` on the 38 lines of §17 | 0 |
| Paper | `SOURCE_DATE_EPOCH=1796860800 <tectonic> --only-cached --untrusted --keep-logs --outdir <dir> paper.tex` | 0 (§II.11) |

## II.5 Fresh build (pinned toolchain, empty build directory)

The tree is a `git archive` export of `lean/` at `e14089979`, in `<scratch>/fresh2/lean`. Its 345 tracked files are blob-identical to the commit: `git hash-object` was compared with `git ls-tree -r e14089979 lean`, giving 0 mismatches, and there were no other files outside `.lake`. The dependency packages were copied into `.lake/packages` at the revisions pinned in `lean/lake-manifest.json` (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). They were used as prebuilt, and Mathlib was not rebuilt. `.lake/build` was **absent** at the start; the log's first line is `start 2026-12-11T00:53:21Z; build dir present: none`. The toolchain is `leanprover/lean4:v4.35.0`.

The procedure is that of §8:
- one `lake build +<module>` per module of `Main`'s local import closure, now 236 modules in topological order (`<scratch>/main-deps-order2.txt`);
- then `lake build +Main`;
- then the default target, `lake build`.

**All 238 invocations exited 0** (2026-12-11T00:53:21Z → 2026-12-11T01:20:27Z; summed wall time 27.0 min). The peak resident set was 11,989 MiB, at `MathProofs.Erdos86.NonOdd682`. The final summary line is `ALL_EXIT=0 end 2026-12-11T01:20:27Z`.

The 13 modules and the final targets:

| # | Module | Exit | Wall (s) | Max RSS (MiB) |
|---:|---|---:|---:|---:|
| 151 | `MathProofs.ErdosGyarfas.DiameterFour.Basic` | 0 | 1.9 | 1,956 |
| 152 | `MathProofs.ErdosGyarfas.DiameterFour.Statements` | 0 | 1.8 | 1,933 |
| 153 | `MathProofs.ErdosGyarfas.DiameterFour.Layers` | 0 | 2.0 | 1,963 |
| 154 | `MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking` | 0 | 2.0 | 1,825 |
| 155 | `MathProofs.ErdosGyarfas.DiameterFour.RadiusThree` | 0 | 3.7 | 2,203 |
| 156 | `MathProofs.ErdosGyarfas.DiameterFour.Reduction` | 0 | 2.3 | 2,041 |
| 157 | `MathProofs.ErdosGyarfas.DiameterFour.Deficit` | 0 | 2.3 | 1,986 |
| 158 | `MathProofs.ErdosGyarfas.DiameterFour.Rooted` | 0 | 2.6 | 2,001 |
| 159 | `MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar` | 0 | 3.0 | 2,056 |
| 160 | `MathProofs.ErdosGyarfas.DiameterFour.TwoHubs` | 0 | 3.0 | 2,010 |
| 161 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46` | 0 | 2.6 | 2,025 |
| 162 | `MathProofs.ErdosGyarfas.DiameterFour.Residual` | 0 | 2.1 | 2,022 |
| 163 | `MathProofs.ErdosGyarfas.DiameterFour` | 0 | 1.8 | 1,987 |
| — | `+Main` | 0 | 6.7 | 7,085 |
| — | default target (`lake build`) | 0 | 11.4 | 1,481 |

The default target's last lines:

```text
✔ [18551/18552] Built Mathproofs.MatrixExponent.Network:c.o (784ms)
✔ [18552/18552] Built mathproofs:exe (3.3s)
Build completed successfully (18552 jobs).
```

The job count is that of §8 plus 12: two jobs (the module and its `:c.o` object) for each of the six new modules.

The build log has the same two kinds of message from other code as in §8:
- Lake's repository-wide module-system hint. It is printed for every module that imports Mathlib directly, here including `Basic`, `NonBacktracking`, `Layers` and `Deficit`.
- 2,717 further warning lines, from the same 33 modules as in §8 (the list of files is identical). They are all in modules that master already contains.

None of the 2,717 lines comes from a diameter-four file. §II.6 compiles those files with warnings as errors.

## II.6 Warnings as errors

The command of §9, in the fresh tree of §II.5:

```sh
cd <scratch>/fresh2/lean
lake env lean -DwarningAsError=true MathProofs/ErdosGyarfas/DiameterFour/<M>.lean
```

| File | Exit | Output |
|---|---:|---|
| `DiameterFour/Basic.lean` | 0 | none |
| `DiameterFour/NonBacktracking.lean` | 0 | none |
| `DiameterFour/RadiusThree.lean` | 0 | none |
| `DiameterFour/Layers.lean` | 0 | none |
| `DiameterFour/Deficit.lean` | 0 | none |
| `DiameterFour/Rooted.lean` | 0 | none |
| `DiameterFour/TwoHubs.lean` | 0 | none |
| `DiameterFour/SingleHubFar.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour46.lean` | 0 | none |
| `DiameterFour/Statements.lean` | 0 | none |
| `DiameterFour/Reduction.lean` | 0 | none |
| `DiameterFour/Residual.lean` | 0 | none |
| `DiameterFour.lean` | 0 | none |

## II.7 Forbidden-token scan

On the 13 files at `e14089979` (the fresh export), with the command of §10 and a second, wider scan:

```sh
cd <scratch>/fresh2/lean
F="MathProofs/ErdosGyarfas/DiameterFour.lean MathProofs/ErdosGyarfas/DiameterFour/*.lean"
grep -nwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial|elab|syntax|run_cmd|initialize|debug" $F
grep -nE "sorryAx|ofReduceBool|skipKernelTC|set_option|decide|Lean\.Elab|Lean\.Meta|@\[" $F
```

Both outputs are empty and both exit codes are 1, meaning no match. So there is no `decide` of any kind (in particular no `decide +kernel`), no `set_option` and no attribute.

The only tactic macros are plain `macro`s that expand to existing tactics. `RadiusThree.lean` keeps `neq` and `nodup` (§10). `Rooted.lean` adds two:
- `neq_at f` closes a goal `u ≠ v` as `neq` does, comparing `f u` and `f v` with `omega` (typically `f = G.dist x`). It also closes `True`.
- `nodup_by t` unfolds `List.Nodup` with `simp only` and runs `t` on each pairwise goal.

Eleven definitions are `noncomputable`: Part I's eight, plus `nbrAt`, `horiz` and `surplus` in `Deficit.lean`, which count over `layer`. None of this affects what the kernel checks.

## II.8 `#print axioms` and the constant sweep

`AxiomAudit140b.lean` (Appendix C) was compiled in the fresh tree:

```sh
cd <scratch>/fresh2/lean
lake env lean <scratch>/audit2/AxiomAudit140b.lean
```

It exits 0. Its 16 `example`s type-check at universe 0. The reductions of Part I and of this tranche, the four restrictions and the three residual-to-gap implications each have exactly the type of their implication between the statement propositions.

The Part I audit (Appendix A) was rerun in the same tree and also exits 0. Its output differs from §11 only in four sweep lines, because three modules grew:
- `Layers`: 35 → 37 constants;
- `Statements`: 8 → 15;
- `Reduction`: 53 → 58;
- the total: 625 → 639.

**Statements, verbatim.** The `#print` output for the eight propositions of Part I is byte-identical to §11 in both audits; they were compared definition by definition. The seven new propositions:

```text
def MathProofs.ErdosGyarfas.DiameterFour.SingleHubSmall.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h : V),
  DiamLE G 4 →
    3 < G.degree h →
      (∀ (v : V), v ≠ h → G.degree v = 3) → (∃ x, G.dist h x = 4) → Fintype.card V ≤ 40 → HasDyadicCycle G
def MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourSmall.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 →
    h ≠ k →
      G.degree h = 4 →
        G.degree k = 4 →
          (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → ¬G.Adj h k → Fintype.card V ≤ 40 → HasDyadicCycle G
def MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdjacent.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 →
    h ≠ k → G.degree h = 4 → G.degree k = 4 → (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → G.Adj h k → HasDyadicCycle G
def MathProofs.ErdosGyarfas.DiameterFour.MixedHubSmall.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 →
    G.degree h = 4 →
      G.degree k = 5 → (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → Fintype.card V ≤ 40 → HasDyadicCycle G
def MathProofs.ErdosGyarfas.DiameterFour.SingleHubResidualGap.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h : V),
  DiamLE G 4 →
    3 < G.degree h →
      (∀ (v : V), v ≠ h → G.degree v = 3) →
        (∃ x, G.dist h x = 4) → 41 ≤ Fintype.card V → Fintype.card V ≤ 44 → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8
def MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourResidualGap.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 →
    h ≠ k →
      G.degree h = 4 →
        G.degree k = 4 →
          (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
            ¬G.Adj h k → Fintype.card V = 42 ∨ Fintype.card V = 44 → HasDyadicCycle G
def MathProofs.ErdosGyarfas.DiameterFour.MixedHubResidualGap.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 →
    G.degree h = 4 →
      G.degree k = 5 →
        (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
          Fintype.card V = 41 ∨ Fintype.card V = 43 ∨ Fintype.card V = 45 → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8
```

The key theorems (`#check`):

```text
@deficit_identity : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj],
  G.Connected →
    ∀ {x : V},
      (∀ (v : V), G.dist x v ≤ 4) →
        (∀ (v : V), G.dist x v ≤ 2 → G.degree v = 3) →
          (∀ (v : V), G.dist x v = 3 → 3 ≤ G.degree v) →
            Fintype.card V + 7 * horiz G x 1 + 3 * horiz G x 2 + horiz G x 3 + 10 * surplus G x 2 + 4 * surplus G x 3 +
                surplus G x 4 =
              46 + ∑ u ∈ layer G x 3, (G.degree u - 3)
@SingleHubFar.card_le_44 : ∀ {V : Type u_1} {G : SimpleGraph V} [inst : Fintype V] [inst_1 : DecidableRel G.Adj]
  {h : V},
  DiamLE G 4 →
    3 < G.degree h →
      (∀ (v : V), v ≠ h → G.degree v = 3) →
        ¬HasCycleOfLength G 4 → ¬HasCycleOfLength G 8 → ∀ {x : V}, G.dist h x = 4 → Fintype.card V ≤ 44
@false_of_top_order : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj] {h k : V},
  DiamLE G 4 →
    h ≠ k →
      3 < G.degree h →
        3 < G.degree k →
          G.degree h + G.degree k ≤ 14 →
            (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
              Fintype.card V = 46 + (G.degree h - 3) + (G.degree k - 3) → False
@false_of_sub_two : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj] {h k : V},
  DiamLE G 4 →
    h ≠ k →
      3 < G.degree h →
        3 < G.degree k →
          G.degree h + G.degree k ≤ 13 →
            (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
              ¬HasCycleOfLength G 8 →
                Fintype.card V + 2 = 46 + (G.degree h - 3) + (G.degree k - 3) →
                  (∀ (x : V), 3 ≤ G.dist h x → 3 ≤ G.dist k x → G.dist x h = 3 ∨ G.dist x k = 3) → False
@false_of_mixed_47 : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj] {h k : V},
  DiamLE G 4 →
    G.degree h = 4 →
      G.degree k = 5 → (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → ¬HasCycleOfLength G 8 → Fintype.card V = 47 → False
@TwoDegreeFour46.false_of_46 : ∀ {V : Type u_1} {G : SimpleGraph V} [inst : Fintype V] [inst_1 : DecidableRel G.Adj]
  {h k : V},
  DiamLE G 4 →
    h ≠ k →
      G.degree h = 4 →
        G.degree k = 4 →
          (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
            ¬G.Adj h k → ¬HasCycleOfLength G 4 → ¬HasCycleOfLength G 8 → Fintype.card V = 46 → False
@card_le_44_of_single_hub : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj],
  DiamLE G 4 →
    ∀ {h : V},
      3 < G.degree h →
        (∀ (v : V), v ≠ h → G.degree v = 3) →
          ¬HasCycleOfLength G 4 → ¬HasCycleOfLength G 8 → (∃ x, G.dist h x = 4) ∧ Fintype.card V ≤ 44
@card_le_44_of_two_degree_four : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj],
  DiamLE G 4 →
    ∀ {h k : V},
      h ≠ k →
        G.degree h = 4 →
          G.degree k = 4 →
            (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
              ¬G.Adj h k → ¬HasCycleOfLength G 4 → ¬HasCycleOfLength G 8 → Fintype.card V ≤ 44
@card_le_45_of_mixed : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj],
  DiamLE G 4 →
    ∀ {h k : V},
      G.degree h = 4 →
        G.degree k = 5 → (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → ¬HasCycleOfLength G 8 → Fintype.card V ≤ 45
```

**`#print axioms`, verbatim:**

```text
'MathProofs.ErdosGyarfas.DiameterFour.deficit_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar.card_le_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.false_of_top_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.false_of_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.false_of_mixed_47' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46.false_of_46' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.card_le_44_of_single_hub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.card_le_44_of_two_degree_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.card_le_45_of_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.singleHubGap_of_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.twoDegreeFourGap_of_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.mixedHubGap_of_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.singleHubTheorem_of_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.twoDegreeFourTheorem_of_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.mixedHubTheorem_of_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.singleHubTheorem_of_small_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.twoDegreeFourTheorem_of_small_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.mixedHubTheorem_of_small_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.singleHubTheorem_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.twoDegreeFourTheorem_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.mixedHubTheorem_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.radius_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Sweep of every constant of the 13 modules.** It walks each module's constants and calls `Lean.collectAxioms` on each:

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
MathProofs.ErdosGyarfas.DiameterFour.Layers: 37 constants (theorems 35, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Deficit: 46 constants (theorems 43, defs 3, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Rooted: 95 constants (theorems 91, defs 4, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoHubs: 45 constants (theorems 45, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar: 173 constants (theorems 167, defs 3, axioms 0, opaques 0, other 3; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46: 115 constants (theorems 109, defs 3, axioms 0, opaques 0, other 3; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Statements: 15 constants (theorems 0, defs 15, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Reduction: 58 constants (theorems 58, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Residual: 27 constants (theorems 27, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour: 0 constants (theorems 0, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = []; non-standard = 0 []
total constants swept: 1140; axiom union = [Quot.sound, Classical.choice, propext]; non-standard = 0
```

No constant depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`; in particular none depends on `sorryAx`. There are no `axiom` declarations, no `opaque` constants, and no `unsafe` or `partial` definitions. Each of `RadiusThree`, `SingleHubFar` and `TwoDegreeFour46` defines a structure `Hyp`. Its inductive type, constructor and recursor are that module's three "other" constants.

## II.9 `leanchecker` replay

The binary was run as in §12: once per module, in the fresh tree, under the same 12 GiB memory cap.

| Module | Exit | Wall (s) | Max RSS (MiB) | Output |
|---|---:|---:|---:|---|
| `MathProofs.ErdosGyarfas.DiameterFour.Basic` | 0 | 2.40 | 1,658 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking` | 0 | 2.40 | 1,498 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.RadiusThree` | 0 | 3.22 | 1,703 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Layers` | 0 | 2.49 | 1,659 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Deficit` | 0 | 2.55 | 1,670 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Rooted` | 0 | 2.65 | 1,661 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoHubs` | 0 | 2.97 | 1,679 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar` | 0 | 3.21 | 1,674 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46` | 0 | 2.84 | 1,670 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Statements` | 0 | 2.39 | 1,655 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Reduction` | 0 | 2.60 | 1,701 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Residual` | 0 | 2.51 | 1,706 | none |
| `MathProofs.ErdosGyarfas.DiameterFour` | 143 | — | — | killed at the memory cap (below) |

**The umbrella run.** Without `--fresh`, `leanchecker <Name>` checks every module whose name starts with `<Name>`, and it replays them all at once. This is the toolchain's own source, `src/lean/LeanChecker.lean`, function `checkOlean`:

```lean
        if !fresh && target.isPrefixOf m || target == m then
          targetModules := targetModules.insert m
  ...
    for m in targetModules do
      tasks := tasks.push (m, ← IO.asTask (replayFromImports m))
```

So `leanchecker MathProofs.ErdosGyarfas.DiameterFour` replays all 13 modules in parallel, each against its own imported environment. In Part I there were seven modules, and the run took 7,560 MiB (§12). With 13 modules it reached the cap after about 6 s:
- the kernel's cgroup OOM killer killed `leanchecker` (`anon-rss:12438124kB`);
- systemd then stopped the scope (`Failed with result 'oom-kill'`), so the exit code is 143.

No module was rejected. The cap was not raised, because the machine is shared with another lane.

**Exact replay.** `CheckAll.lean` (Appendix D) imports the toolchain's `LeanChecker` module. It calls the same function, `replayFromImports`, on exactly the 13 named modules, one after another, with no prefix expansion. `replayFromImports` throws if the kernel rejects a declaration (`Lean.Kernel.Environment.replay` in `src/lean/Lean/Replay.lean`), so each `ok` line is printed only after its module passes.

```sh
cd <scratch>/fresh2/lean
systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 /usr/bin/time -f "wall=%e s maxrss=%M KB" \
  timeout 900 lake env lean <scratch>/lc1/CheckAll.lean
```

```text
replayed MathProofs.ErdosGyarfas.DiameterFour: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Basic: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.RadiusThree: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Layers: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Deficit: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Rooted: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoHubs: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Statements: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Reduction: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Residual: ok
wall=12.75 s maxrss=2442696 KB
exit=0
```

All 13 modules pass, including the umbrella, with a peak of 2,385 MiB.

**Negative controls.** The binary on a module that does not exist:

```text
uncaught exception: Could not find any oleans for: MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist
Command exited with non-zero status 1
wall=1.89 s maxrss=832792 KB
exit=1
```

`CheckMissing.lean` is `CheckAll.lean` naming only that module:

```text
<scratch>/lc1/CheckMissing.lean:13:0: error: object file '<scratch>/fresh2/lean/.lake/build/lib/lean/MathProofs/ErdosGyarfas/DiameterFour/DoesNotExist.olean' of module MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist does not exist
Command exited with non-zero status 1
wall=0.77 s maxrss=833492 KB
exit=1
```

## II.10 CI

The workflow is "Lean Action CI", as in §13.

| Head | Event | Run | Result | Created → updated (UTC) |
|---|---|---|---|---|
| `e14089979` (Lean) | push | 48685324463 | success | 2026-12-11 00:52:06 → 01:22:13 |
| `e14089979` | pull_request | 48685330943 | success | 2026-12-11 00:52:08 → 01:21:19 |

The logs of both runs show all 13 modules being compiled, not restored from cache:
- run 48685324463 has, for example, `Built MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar (8.1s)`;
- run 48685330943 has `Built MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar (8.3s)`.

Both end with `Build completed successfully (18552 jobs)`, the job count of the fresh build in §II.5. The commit that adds this Part II changes no Lean file. Its CI is reported with the lane's final status, not here.

## II.11 Paper

The preprint keeps its folder, `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/`, and its three files. All three were revised:
- `paper.tex`, sha256 `58bede55b575d55e91008a61dacc948ee06803ee44ba14e5b6fbbe30694d22b6`;
- `paper.pdf`, sha256 `2c504ad96cac27badd5a3dfa9d5f3c981d95bc6a9ebeda645aacb532fdcde693`;
- `README.md`.

The new title is "Erdős–Gyárfás in diameter four with one or two exceptional degrees: the radius-three theorem and order bounds in Lean, and a reduction to finitely many enumerated cases".

The build command is that of §15. Tectonic 0.17.0 ran offline from its cached bundle, and the build exited 0. The captured stdout covers every TeX pass and contains no warning: no overfull or underfull box, and no undefined reference or citation.

The PDF has 14 pages, made by `xdvipdfmx`. All 20 fonts are embedded Latin Modern Type 1C subsets. A second build into a new directory gave a byte-identical PDF. Every page was rendered at 70 dpi with `pdftoppm` and inspected.

The paper claims exactly what Lean proves:
- §§3–4, from Part I: the radius-three theorem, the order bounds and parities, and the adjacent-hub reduction.
- §5: the deficits at a root (Definition 5.1), the deficit identity (Theorem 5.2), and Lemmas 5.3 and 5.4.
- §6: Theorem 6.1 (`SingleHubFar.card_le_44`) and Corollary 6.2 (`card_le_44_of_single_hub`).
- §7: Lemma 7.1, Corollaries 7.4 and 7.6, and Theorems 7.2, 7.3 and 7.5 (`false_of_top_order`, `false_of_sub_two`, `TwoDegreeFour46.false_of_46`).
- §8: Proposition 8.1, the restrictions from Theorem 1.1. Theorems 8.2 and 8.3: the headline from the restrictions together with the gap propositions, or with the residual ones.

The paper states S, T and M as Lean propositions. Its abstract, the status table and §10 say that they are not proved. It names the unproved inputs: the restrictions of Theorem 1.1 (Definition 2.4) and the three residual propositions (Definition 2.6). It makes no claim about the general conjecture and no priority claim.

`CONTENTS.md` keeps the entry under "Additional preprints" and marks three things:
- the radius-three theorem **[PROVED]**;
- the written gap proofs **[PROVED]**;
- the headline **[REDUCED]**, to the restrictions and the residual propositions.

The preprint's `README.md` and `lean/docs/erdos-gyarfas-diameter-four-hubs.md` were rewritten to match.

## II.12 Observations for the coordinator

1. **Closing the headline** now needs the four restrictions of Theorem 5.1 and the three residual propositions (§II.1).
   - The residual cases are exactly the dossier's enumerations. S at 41–44 has 4,904 chart cases and T at 42 and 44 has 1,289. M at 41, 43 and 45 needs up to 10.9 million recursive states (Part I §14). They would need a verified enumerator, or certificates the kernel can check.
   - The restrictions would need Ducoffe–Dumitru's SAT computation, or a new argument for each order up to 40.
2. **`leanchecker` on an umbrella name** checks every submodule in parallel (§II.9). When memory is capped, name the leaf modules, or call `replayFromImports` as `CheckAll.lean` does.

## II.13 Files (sha256)

**Files this tranche added or changed.**

| File | Change | sha256 |
|---|---|---|
| `lean/MathProofs/ErdosGyarfas/DiameterFour.lean` | modified, in `e14089979` | `6d2531730907d0a1b5d4d1e928135f1d1b575f9ddc44e234bcb811867e33b026` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Layers.lean` | modified, in `e14089979` | `8345816b0d2e8f9c296557d5818e29323a7135ebd57ad38622a6df6eb95f0ee6` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Statements.lean` | modified, in `e14089979` | `89fe96a507c4a674cd31f35a16306945c618920cc8b8648f0faa24220ca8a6f3` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Reduction.lean` | modified, in `e14089979` | `46dee421e4706ed239f8005b644b0af316e35a6190162581c1820ad30fadcd42` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Deficit.lean` | added, in `e14089979` | `9187b1afaeb57b12e0b46f0cf08743bf94af18675ff7de01133346e3cde8bb7c` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Rooted.lean` | added, in `e14089979` | `609caf774ec434bab921be4d662b7dbb733385496f2f2cf2e82ffa8c9cb54277` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoHubs.lean` | added, in `e14089979` | `629cfac4fb0c83825df69db01de92a73a4cb6b0e678d8f2f80d1c038fd3d426d` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/SingleHubFar.lean` | added, in `e14089979` | `96632b094318897843f6065ca7234c88718390a3d54610df7f00377e3403eb4a` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour46.lean` | added, in `e14089979` | `db43df4d1a88c74a36e18d0b0c8aec7271eac718626fef9de45afc52b917b700` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Residual.lean` | added, in `e14089979` | `7f1117ff353760bf192a29e3d982a7f3eaad990f534fc6cd0846ac8fe69fc2c5` |
| `lean/docs/erdos-gyarfas-diameter-four-hubs.md` | rewritten, with the receipt commit | `8f9a894321548b261e458c91e21f812749e7dd67f578d674a195188ceba78603` |
| `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.tex` | rewritten, with the receipt commit | `58bede55b575d55e91008a61dacc948ee06803ee44ba14e5b6fbbe30694d22b6` |
| `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.pdf` | rebuilt, with the receipt commit | `2c504ad96cac27badd5a3dfa9d5f3c981d95bc6a9ebeda645aacb532fdcde693` |
| `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/README.md` | rewritten, with the receipt commit | `7b7783fc7ece99d30c43a103ef3a1c9d67903c041d528e4e0b37379c14eee35a` |
| `CONTENTS.md` | one entry replaced, with the receipt commit | `6de495af0dd28f9de09da99736b5b08219926ae3e4b98192fd44f01705a791e7` |
| `VERIFY-140.md` | Part II appended, plus a one-line pointer under the title, with the receipt commit | — |

`lean/Mathproofs.lean`, `Basic.lean`, `NonBacktracking.lean` and `RadiusThree.lean` are unchanged since Part I; their sha256 values are those of §17. The dossier is unchanged: all 38 files match the list of §17.

## Appendix C. `AxiomAudit140b.lean`

This file is not part of the PR. It was compiled with `lake env lean` in the fresh build tree (§II.8). Its sha256 is `7e5da74bff13d4862a799d44e56739f180df45cad790a578630c87bb6b4f9cac`.

```lean
import MathProofs.ErdosGyarfas.DiameterFour

/-! Verification-lane audit for PR #140, Part II (not part of the PR). -/

open Lean Elab Command
open MathProofs.ErdosGyarfas.DiameterFour

-- The Part I reductions still inhabit the statement propositions verbatim.
example : DucoffeDumitruOrder40.{0} → SingleHubGap.{0} → SingleHubTheorem.{0} :=
  singleHubTheorem_of
example : DucoffeDumitruOrder40.{0} → DucoffeDumitruCubic48.{0} → TwoDegreeFourGap.{0} →
    TwoDegreeFourTheorem.{0} := twoDegreeFourTheorem_of
example : DucoffeDumitruOrder40.{0} → MixedHubGap.{0} → MixedHubTheorem.{0} :=
  mixedHubTheorem_of
-- Theorem 5.1 implies each profile restriction.
example : DucoffeDumitruOrder40.{0} → SingleHubSmall.{0} := singleHubSmall_of
example : DucoffeDumitruOrder40.{0} → TwoDegreeFourSmall.{0} := twoDegreeFourSmall_of
example : DucoffeDumitruCubic48.{0} → TwoDegreeFourAdjacent.{0} := twoDegreeFourAdjacent_of
example : DucoffeDumitruOrder40.{0} → MixedHubSmall.{0} := mixedHubSmall_of
-- Each old gap proposition follows from its residual part.
example : SingleHubResidualGap.{0} → SingleHubGap.{0} := singleHubGap_of_residual
example : TwoDegreeFourResidualGap.{0} → TwoDegreeFourGap.{0} := twoDegreeFourGap_of_residual
example : MixedHubResidualGap.{0} → MixedHubGap.{0} := mixedHubGap_of_residual
-- The headline theorems from the restrictions and the residual parts.
example : SingleHubSmall.{0} → SingleHubResidualGap.{0} → SingleHubTheorem.{0} :=
  singleHubTheorem_of_small_residual
example : TwoDegreeFourSmall.{0} → TwoDegreeFourAdjacent.{0} → TwoDegreeFourResidualGap.{0} →
    TwoDegreeFourTheorem.{0} := twoDegreeFourTheorem_of_small_residual
example : MixedHubSmall.{0} → MixedHubResidualGap.{0} → MixedHubTheorem.{0} :=
  mixedHubTheorem_of_small_residual
-- The headline theorems from Theorem 5.1 and the residual parts.
example : DucoffeDumitruOrder40.{0} → SingleHubResidualGap.{0} → SingleHubTheorem.{0} :=
  singleHubTheorem_of_residual
example : DucoffeDumitruOrder40.{0} → DucoffeDumitruCubic48.{0} → TwoDegreeFourResidualGap.{0} →
    TwoDegreeFourTheorem.{0} := twoDegreeFourTheorem_of_residual
example : DucoffeDumitruOrder40.{0} → MixedHubResidualGap.{0} → MixedHubTheorem.{0} :=
  mixedHubTheorem_of_residual

#print SingleHubTheorem
#print TwoDegreeFourTheorem
#print MixedHubTheorem
#print DucoffeDumitruOrder40
#print DucoffeDumitruCubic48
#print SingleHubSmall
#print TwoDegreeFourSmall
#print TwoDegreeFourAdjacent
#print MixedHubSmall
#print SingleHubGap
#print TwoDegreeFourGap
#print MixedHubGap
#print SingleHubResidualGap
#print TwoDegreeFourResidualGap
#print MixedHubResidualGap
#check @deficit_identity
#check @SingleHubFar.card_le_44
#check @false_of_top_order
#check @false_of_sub_two
#check @false_of_mixed_47
#check @TwoDegreeFour46.false_of_46
#check @card_le_44_of_single_hub
#check @card_le_44_of_two_degree_four
#check @card_le_45_of_mixed
#print axioms deficit_identity
#print axioms SingleHubFar.card_le_44
#print axioms false_of_top_order
#print axioms false_of_sub_two
#print axioms false_of_mixed_47
#print axioms TwoDegreeFour46.false_of_46
#print axioms card_le_44_of_single_hub
#print axioms card_le_44_of_two_degree_four
#print axioms card_le_45_of_mixed
#print axioms singleHubGap_of_residual
#print axioms twoDegreeFourGap_of_residual
#print axioms mixedHubGap_of_residual
#print axioms singleHubTheorem_of_residual
#print axioms twoDegreeFourTheorem_of_residual
#print axioms mixedHubTheorem_of_residual
#print axioms singleHubTheorem_of_small_residual
#print axioms twoDegreeFourTheorem_of_small_residual
#print axioms mixedHubTheorem_of_small_residual
#print axioms singleHubTheorem_of
#print axioms twoDegreeFourTheorem_of
#print axioms mixedHubTheorem_of
#print axioms radius_three

run_cmd do
  let env ← getEnv
  let mods : List Name := [`MathProofs.ErdosGyarfas.DiameterFour.Basic,
    `MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking,
    `MathProofs.ErdosGyarfas.DiameterFour.RadiusThree,
    `MathProofs.ErdosGyarfas.DiameterFour.Layers,
    `MathProofs.ErdosGyarfas.DiameterFour.Deficit,
    `MathProofs.ErdosGyarfas.DiameterFour.Rooted,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoHubs,
    `MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46,
    `MathProofs.ErdosGyarfas.DiameterFour.Statements,
    `MathProofs.ErdosGyarfas.DiameterFour.Reduction,
    `MathProofs.ErdosGyarfas.DiameterFour.Residual,
    `MathProofs.ErdosGyarfas.DiameterFour]
  let mut total : Nat := 0
  let mut allUnion : NameSet := {}
  let mut allBad : Nat := 0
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
        allUnion := allUnion.insert a
        if !([`propext, `Classical.choice, `Quot.sound].contains a) then
          bad := bad.push c
    total := total + consts.size
    allBad := allBad + bad.size
    logInfo m!"{modName}: {consts.size} constants (theorems {nThm}, defs {nDef}, axioms {nAx}, opaques {nOpq}, other {nOther}; unsafe {nUnsafe}, partial {nPartial}); axiom union = {union.toList}; non-standard = {bad.size} {bad.toList}"
  logInfo m!"total constants swept: {total}; axiom union = {allUnion.toList}; non-standard = {allBad}"
```

## Appendix D. `CheckAll.lean`

This file is not part of the PR. It was compiled with `lake env lean` in the fresh build tree (§II.9). Its sha256 is `4fcfb43784e0721d1db53de6b95acd624254d92c5ff4158f911f2a7887cb8947`. `CheckMissing.lean` (sha256 `c5fb852f2209d38a516d9e81c061f7074969b57cafaff5a4803332bd262acea8`) differs only in its module docstring and in naming `MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist` as the only module.

```lean
import LeanChecker

/-! Run `leanchecker`'s own non-fresh check (`replayFromImports`) on exactly the modules named
below, without the module-name prefix expansion of `leanchecker <Module>`. Verification lane only. -/

open Lean

unsafe def checkExactly (mods : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  for m in mods do
    replayFromImports m
    IO.println s!"replayed {m}: ok"

#eval checkExactly [`MathProofs.ErdosGyarfas.DiameterFour, `MathProofs.ErdosGyarfas.DiameterFour.Basic, `MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking, `MathProofs.ErdosGyarfas.DiameterFour.RadiusThree, `MathProofs.ErdosGyarfas.DiameterFour.Layers, `MathProofs.ErdosGyarfas.DiameterFour.Deficit, `MathProofs.ErdosGyarfas.DiameterFour.Rooted, `MathProofs.ErdosGyarfas.DiameterFour.TwoHubs, `MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46, `MathProofs.ErdosGyarfas.DiameterFour.Statements, `MathProofs.ErdosGyarfas.DiameterFour.Reduction, `MathProofs.ErdosGyarfas.DiameterFour.Residual]
```

---

# Part III: third formalization tranche (math-formalize2-140)

**Verdict: PARTIAL (headline).** S, T and M are still not Lean theorems. This tranche proves in Lean the order-44 case of T, which the dossier settles only by enumeration (`n44-t0.cpp`, `n44-not0.cpp`). With two nonadjacent degree-four hubs, no C4 and no C8, the order is not 44 (`TwoDegreeFour44.false_of_44`). The proof follows the dossier's case analysis down to five labelled charts, whose 249 rows are refuted by certificates. The certificates are untrusted data. For each row the Lean kernel evaluates a checker, `Completion.check`, which is proved sound (`Completion.check_sound`), with `decide +kernel`, not `native_decide`.

So T's residual proposition shrinks from orders 42 and 44 to order 42 (`TwoDegreeFourResidualGap42`). The other unproved inputs are those of Part II, unchanged:
- the four restrictions of Ducoffe–Dumitru Theorem 5.1;
- `SingleHubResidualGap` (S at orders 41–44) and `MixedHubResidualGap` (M at orders 41, 43 and 45).

No statement of Parts I and II was changed or weakened (§III.3).

| Bar item | Result |
|---|---|
| Headline S/T/M unconditional | **Not met.** Proved from the restrictions of Theorem 5.1 and three residual propositions, now with T at order 42 only (§III.1). |
| Headline and prior hypotheses not weakened | **Met.** The 15 propositions of Parts I and II are byte-identical. All earlier theorems are still proved, with unchanged statements (§III.3). |
| Largest proved increment | Order 44 in T (`TwoDegreeFour44.false_of_44`). Hence the order is at most 42 (`card_le_42_of_two_degree_four`), and `TwoDegreeFourResidualGap42` implies `TwoDegreeFourResidualGap`. Also new: a certificate checker that the kernel evaluates, with a soundness proof (`Completion`) (§§III.2, III.4). |
| Fresh build, pinned toolchain, empty build directory | **Met.** 261 modules one at a time, then `+Main`, then the default target. All 263 invocations exit 0, from an empty build directory (§III.6). |
| No `sorry`, `admit` or `native_decide` | None in the 38 files. The 249 certificate rows use `decide +kernel`, which the kernel evaluates. Plain `decide` checks small finite facts about the charts (§III.8). |
| `#print axioms` | Only `propext`, `Classical.choice` and `Quot.sound`, for all 2,491 constants of the 38 modules (§III.9) |
| `leanchecker` replay | All 38 modules pass. The binary passes the 36 modules whose names are not a prefix of another module's name. `replayFromImports` passes all 38 (§III.10). |
| CI | Green on the Lean commit `88d523db9`, push and pull_request. Both logs compile all 38 modules (§III.11) |
| Paper PDF | `paper.pdf`: 17 pages, sha256 `0cb744ae…` (§III.12) |

**Run details**
- Lane: math-formalize2-140, on nibbles, 2026-12-10 (the runs are dated 2026-12-11 UTC). It works in the worktree of Parts I and II, on a detached head.
- Start: PR head `022b5f551c16119a12d91464b969b233b1ef21df` (Part II). Master was still `07cd3e281292b9e13387a5982d4298a4bdfb8d5c`, an ancestor of the PR head, so no merge was needed (`git merge-base --is-ancestor 07cd3e281 HEAD`, exit 0). This was re-checked before the receipt commit (`git ls-remote origin refs/heads/master`).
- Lean commit: **`88d523db959012819ba1a22b558836142e9612ef`**, "Prove two degree-four hubs at order 44 in Lean with kernel-checked certificates". It adds 25 Lean modules and the certificate generator with its README, and changes three Lean files (30 files, 5,819 insertions, 15 deletions).
- Receipt, paper and documentation commit: the commit that adds this Part III. It changes no Lean file.
- The dossier:
  - The lane changed no dossier file. It added one folder, `two-degree-four/lean-certificate/`, holding the generator and its README, as `research/eg-doubling-density/lean-certificate/` does for that preprint.
  - `git diff --stat 022b5f551 88d523db9 -- research/eg-diameter-four-hubs` lists only those two files.
  - All 38 dossier files still match the sha256 list of §17 (`sha256sum -c`, exit 0).
  - `two-degree-four/replay.sh` compiles only its four named programs, so the new folder is not part of the replay. It was rerun anyway, without `LEAN` (`CXX=g++ bash research/eg-diameter-four-hubs/two-degree-four/replay.sh`). It exits 0 in 4.9 s. Every line of `SHA256SUMS` and all four enumeration logs (`N42-NOT0.log`, `N42-T0.log`, `N44-NOT0.log`, `N44-T0.log`) report `OK`.
- Builds ran one at a time. Free disk stayed above 470 GB, well over the 100 GB floor.

## III.1 The exact remaining gap

Lean proves, in `Residual.lean`:
- `twoDegreeFourResidualGap_of_42 : TwoDegreeFourResidualGap42 → TwoDegreeFourResidualGap`
- `twoDegreeFourTheorem_of_small_residual42 : TwoDegreeFourSmall → TwoDegreeFourAdjacent → TwoDegreeFourResidualGap42 → TwoDegreeFourTheorem`
- `twoDegreeFourTheorem_of_residual42 : DucoffeDumitruOrder40 → DucoffeDumitruCubic48 → TwoDegreeFourResidualGap42 → TwoDegreeFourTheorem`

S and M are as in Part II (§II.1). The unproved inputs are now:

| Unproved input | Content | Settled outside Lean by |
|---|---|---|
| `SingleHubSmall`, `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent`, `MixedHubSmall` | The four restrictions (§II.1) | Theorem 5.1(1), and for `TwoDegreeFourAdjacent` Theorem 5.1(3) |
| `SingleHubResidualGap` | `SingleHubGap` at 41 ≤ n ≤ 44 | `single-hub/PROOF.md`: C++ enumeration of 4,904 rooted chart cases |
| `TwoDegreeFourResidualGap42` | `TwoDegreeFourGap` at n = 42 | `two-degree-four/N42-N44-PROOF.md`: C++ enumeration of 1,253 search rows (431 in `n42-t0.cpp`, 822 in `n42-not0.cpp`) |
| `MixedHubResidualGap` | `MixedHubGap` at n ∈ {41, 43, 45} | `mixed-hubs/PROOF.md` (45), `N43-PROOF.md` (43), `N41-ENUMERATION.md` (41): C++ enumerations (Part I §14) |

Part II's `TwoDegreeFourResidualGap` covers n ∈ {42, 44}, which the dossier searches in 1,289 rows. It shrinks to `TwoDegreeFourResidualGap42`, n = 42, whose dossier search has 1,253 rows. Order 44, the dossier's other 36 rows, is proved.

**Why the remaining cases stay open.** The brief asks for the smallest case first. Order 44 is the smaller part of T. Order 42 is 1,253 of T's 1,289 rows, and its case analysis is wider:
- At a far vertex, the deficit identity has right-hand side 4 + t(x) instead of 2 + t(x), so many more local configurations survive.
- The dossier cuts down its rows with symmetries of the rooted tree and swaps of child subtrees (`N42-N44-PROOF.md`). A Lean proof would have to justify each of these.

The dossier's search for M at order 41 covers 34,115 hub placements and 10,853,633 recursive states (`N41-ENUMERATION.md`), and S has 4,904 chart cases. The method of this tranche applies to them in principle: charts fixed by a written case analysis, and rows refuted by kernel-checked certificates. Their case analyses were not formalized here.

The four restrictions of Theorem 5.1 were not attempted either. Ducoffe and Dumitru prove Theorem 5.1 by a SAT-modulo-symmetries search over all graphs in its range, not by a written case analysis, so there is no source argument to transcribe. Their statements in Lean are unchanged, and so is the verbatim check of §II.3.

## III.2 What is new in Lean

All paths are under `lean/MathProofs/ErdosGyarfas/DiameterFour/`.

| Module | Lines | Content |
|---|---:|---|
| `Completion.lean` (new) | 880 | Completions (`IsCompletion`: a graph on `Fin n` with the target degrees, no C4, no C8 and `DiamLE H 4`). States as bit masks (`Inv`) and `Refuted`. The certificate type `Cert` and the checker `check`, written with recursors and the kernel's built-in operations on natural numbers. **`check_sound`**. Labellings: `bijective_of_labelling`, `false_of_labelling`. |
| `TwoDegreeFour44/Charts.lean` (new) | 98 | The rooted tree on the labels 0–21, the closed labels `cl`, and the five charts `ChartA.E`, …, `ChartB2c.E` |
| `TwoDegreeFour44/Basic.lean` (new) | 485 | Layer counts at a root (`even_horiz`, `fold`, `eq_of_horiz_four`) and climbing the layers (`false_of_common_flat`). The hypotheses `TwoDegreeFour44.Hyp`, `Hyp.identity`, `Hyp.both_of_excess`, and **`Hyp.false_of_chart_labels`**: a labelling of the graph by a chart contradicts the refutation of the matching row. |
| `TwoDegreeFour44/CaseA.lean` (new) | 367 | No far vertex is at distance four from both hubs: `Hyp.false_of_a1` (two folds), `Hyp.false_of_a2` (one edge inside layer three, chart A), `Hyp.false_of_t0` |
| `TwoDegreeFour44/CaseB.lean` (new) | 1,113 | `Hyp.exists_far_two_nbrs`, `Hyp.sees_hub`, `Hyp.deficits_of_one`, `Hyp.deficits_of_both`. One hub at distance three: `Hyp.false_of_b1_core` (charts B1h, B1s). Both hubs at distance three: `Hyp.false_of_b2_core` (charts B2s, B2c). **`Hyp.false_of_44`**. |
| `TwoDegreeFour44.lean` (new) | 47 | **`TwoDegreeFour44.false_of_44`**, with explicit hypotheses |
| `TwoDegreeFour44/Chart*/Rows*.lean` (new, generated) | 1,967 | 14 modules: for each row, a certificate (`noncomputable def r_p_q_c : Cert`) and the theorem `r_p_q`, proved by `check_sound` and `decide +kernel` |
| `TwoDegreeFour44/Chart*/All.lean` (new, generated) | 186 | 5 modules: `Chart*.refuted`, covering every row of the chart |
| `Residual.lean` | 188 | Adds `card_le_42_of_two_degree_four`, `twoDegreeFourResidualGap_of_42`, `twoDegreeFourTheorem_of_small_residual42` and `twoDegreeFourTheorem_of_residual42` |
| `Statements.lean` | 191 | Adds `TwoDegreeFourResidualGap42` |
| `DiameterFour.lean` | 45 | Docstring only (the module list). It still imports only `Residual`, which now imports `TwoDegreeFour44`. |

The generator is `research/eg-diameter-four-hubs/two-degree-four/lean-certificate/certgen.cpp` (537 lines). Its README (59 lines) says what is certified and how to regenerate the modules.

The case analysis follows `N42-N44-PROOF.md` and is written out in the paper (§8). Two differences from the dossier:
- At t = 0 the dossier searches 18 orbits of the 231 hub placements under the chart's symmetries. Lean does not use the symmetries; it refutes all 231 placements on chart A.
- The dossier's 16 rows at t = 1 (eight rim slots, two fold placements) are the rows of B1h and B1s. Its two rows at t = 2 are B2s and B2c.

The Lean proof has 249 rows against the dossier's 36.

## III.3 Statement fidelity

**Parts I and II statements unchanged.** As in §II.3, the source text of each definition (from `def` to the next blank line) was hashed at the tranche's start, `022b5f551`, and at the Lean commit `88d523db9`. The table gives the first 16 hex digits of each sha256. All 15 earlier definitions are byte-identical, and their digests equal those of §II.3 at `e14089979`.

| Definition | `022b5f551` | `88d523db9` |
|---|---|---|
| `SingleHubTheorem` | `c76562d9b2011743` | `c76562d9b2011743` |
| `TwoDegreeFourTheorem` | `c0045f756e90999a` | `c0045f756e90999a` |
| `MixedHubTheorem` | `17affdc4189ce2fe` | `17affdc4189ce2fe` |
| `DucoffeDumitruOrder40` | `44bd7cf8ae98f473` | `44bd7cf8ae98f473` |
| `DucoffeDumitruCubic48` | `7feb7c3c230e925c` | `7feb7c3c230e925c` |
| `SingleHubSmall` | `6eb191055e2dde1d` | `6eb191055e2dde1d` |
| `TwoDegreeFourSmall` | `dbac043e7b6d3d77` | `dbac043e7b6d3d77` |
| `TwoDegreeFourAdjacent` | `ea893c67e649f019` | `ea893c67e649f019` |
| `MixedHubSmall` | `5799bb11f92fb4ad` | `5799bb11f92fb4ad` |
| `SingleHubGap` | `8da3f5aaf6357dcf` | `8da3f5aaf6357dcf` |
| `TwoDegreeFourGap` | `2ae61d3394f0590e` | `2ae61d3394f0590e` |
| `MixedHubGap` | `20f59d49f6f26eaf` | `20f59d49f6f26eaf` |
| `SingleHubResidualGap` | `1aa603c0efb25335` | `1aa603c0efb25335` |
| `TwoDegreeFourResidualGap` | `80298af684de3e9d` | `80298af684de3e9d` |
| `TwoDegreeFourResidualGap42` (new) | — | `f345e697c87431b8` |
| `MixedHubResidualGap` | `263218f9d82a395d` | `263218f9d82a395d` |

`git diff 022b5f551 88d523db9 -- lean/MathProofs/ErdosGyarfas/DiameterFour/Statements.lean` adds `TwoDegreeFourResidualGap42`, and otherwise changes only the module docstring and one section header. `Residual.lean` gains one import and four theorems, and otherwise changes only docstrings. The umbrella `DiameterFour.lean` changes only its docstring. No other Lean file of Parts I and II changed.

The Part I and Part II audits (Appendices A and C) were rerun in the fresh tree (§III.9). Their `example`s still type-check. Their `#print` output for the 15 propositions is identical to Part II's (§II.8).

**New statements.**
- `TwoDegreeFourResidualGap42` is `TwoDegreeFourResidualGap` with the order condition `Fintype.card V = 42 ∨ Fintype.card V = 44` narrowed to `Fintype.card V = 42`. Nothing else differs (printed in §III.9).
- `TwoDegreeFour44.false_of_44` concludes `False` from:
  - claim T's hypotheses: `DiamLE G 4`, `h ≠ k`, both hubs of degree four, and every other vertex cubic;
  - `¬G.Adj h k`, no C4 and no C8;
  - `Fintype.card V = 44`.

  These are the hypotheses of Part II's `TwoDegreeFour46.false_of_46`, with 44 in place of 46.
- `card_le_42_of_two_degree_four` has the hypotheses of `card_le_44_of_two_degree_four` and concludes `Fintype.card V ≤ 42`.

The audit's `example`s give the three bridge theorems exactly the types of §III.1.

**Theorem 5.1 transcription.** `DucoffeDumitruOrder40` and `DucoffeDumitruCubic48` are unchanged (table above). So §II.3's verbatim comparison with `main_3.tex` of arXiv:2609.28594v1 still holds.

## III.4 The certificates: what is trusted

The order-44 proof has two parts:
1. A case analysis, written in Lean (`Basic`, `CaseA`, `CaseB`). It shows that every graph in the order-44 case is labelled by one of five charts, with its hubs at the labels of one of the chart's rows (paper §8.2).
2. For each row, a certificate showing that no completion of the chart exists.

**What the kernel checks.** Each row is a theorem of this form (here chart B2c):

```lean
theorem r_18_20 : Refuted 44 [(18, 4), (20, 4)] (init 44 E cl 18 20) :=
  check_sound (R := []) refuted_nil r_18_20_c _ _ _ (by decide +kernel)
```

The goal left to `decide +kernel` is `check 44 [] [(18, 4), (20, 4)] r_18_20_c P A S = true`, for the row's initial state `(P, A, S) = init 44 E cl 18 20`. `decide +kernel` has the kernel itself reduce the decision procedure to `true`. Nothing is compiled. Unlike `native_decide`, it adds no axiom: a `native_decide` proof depends on `Lean.ofReduceBool`, and the sweep finds no such axiom (§III.9).

**Soundness.** `check_sound` is proved in `Completion.lean` and uses only the standard axioms. It says: if `check` accepts a certificate for a state, the state is refuted. That is, no completion `H` satisfies `Inv H P A S`. A completion is a graph on `Fin 44` with the target degrees, no C4, no C8 and `DiamLE H 4`.

`Hyp.false_of_chart_labels` turns a labelling of `G` by a chart into such a completion, consistent with the row's initial state. So neither the certificates nor the generator need to be trusted. A wrong certificate makes the kernel evaluation return `false`, and its module fails to compile. The definitions in `Completion.lean` are internal to the proof and cannot make the final statement wrong. What must be read is the statement of `TwoDegreeFour44.false_of_44` and of the bridge theorems (§III.3).

**Generator reproducibility.** The generator was taken from the Lean commit, built, and rerun with the command of its README, in a scratch directory:

```sh
git show 88d523db9:research/eg-diameter-four-hubs/two-degree-four/lean-certificate/certgen.cpp \
  > <scratch>/regen3/src/certgen.cpp     # sha256 17bf93be6f9309530dce0bfa249a06c72416bb97773cdef0b8cc184c89198173
g++ -O2 -std=c++17 -Wall -Wextra certgen.cpp -o certgen      # g++ 13.3.0
for c in A B1h B1s B2s B2c; do ./certgen $c out/Chart$c 24 4000 32; done
```

Both commands exit 0, and the compile prints no warning. The five runs take 4.7 s together. All 19 generated modules are byte-identical to the commit (`cmp` on each file: 0 differ). The generator's log reports 249 rows and 61,743 certificate nodes: A 41,321, B1h 18,680, B1s 520, B2s 611 and B2c 611. No row was split into pieces. So no certificate uses `hole`, and every row is proved with `R = []` (`grep` finds `check_sound (R := []) refuted_nil` in all 249 row theorems and no `.hole`).

**Chart cross-check.** The generator keeps its own copy of the charts' edge lists, which it uses only to search. `PRINT_E=1` prints that copy. Lean's `Chart*.E` were printed with `#eval` in the fresh tree (`ChartEdges.lean`, Appendix F) and compared as sets of edges (`compare_edges.py`, Appendix F):

```text
chart A: lean 44 edges (44 distinct), generator 44 (44 distinct), loops 0, max label 43, same set: True
chart B1h: lean 45 edges (45 distinct), generator 45 (45 distinct), loops 0, max label 43, same set: True
chart B1s: lean 45 edges (45 distinct), generator 45 (45 distinct), loops 0, max label 43, same set: True
chart B2s: lean 45 edges (45 distinct), generator 45 (45 distinct), loops 0, max label 43, same set: True
chart B2c: lean 45 edges (45 distinct), generator 45 (45 distinct), loops 0, max label 43, same set: True
ALL_SAME
```

The script's first run, inside `fresh_checks3.sh`, exited 1 and printed `MISMATCH`. The fault was in the script: Lean prints each `#eval` list wrapped over several lines, and the parser read only the first line, so it saw 14 edges per chart. Fixed to read each whole bracketed list, the script was rerun on the same two inputs and gave the output above, exit 0. Both logs are kept.

A different copy could not make Lean accept anything false: a certificate for the wrong chart would fail its kernel check. The equality shows that the certificates were searched on the charts that Lean uses.

## III.5 Commands

All Lean commands were run from `lean/` with `PATH=$HOME/.elan/bin:$PATH` (toolchain `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`).

| Step | Command | Exit |
|---|---|---:|
| Worktree build | `lake build MathProofs.ErdosGyarfas.DiameterFour` | 0 (1315 jobs) |
| Warnings as errors, worktree (each of the 38 files) | `lake env lean -DwarningAsError=true <file>` | 0, no output |
| Fresh export | `git archive 88d523db9 lean \| tar -x -C <scratch>/t3/fresh3` | 0 |
| Fresh build | `<scratch>/t3/fresh_seq_build3.sh` (§III.6) | 0 (all 263 invocations) |
| Fresh checks | `<scratch>/t3/fresh_checks3.sh` (§§III.7, III.9, III.10) | 0 for 81 of the 83 logged checks. The two negative controls exit 1, as intended (§III.10). The chart comparison's first run exited 1 because of a parser bug in the script; its log is not among the 83, and the rerun after the fix exits 0 (§III.4). |
| Exact kernel replay | `lake env lean <scratch>/t3/lc3/CheckAll.lean` (§III.10) | 0 |
| Exact replay, negative control | `lake env lean <scratch>/t3/lc3/CheckMissing.lean` | 1, as intended |
| Paper's Lean names | `lake env lean <scratch>/t3/audit3/PaperNames.lean` (Appendix F) | 0 |
| Chart cross-check | `lake env lean <scratch>/t3/audit3/ChartEdges.lean`, then `python3 -I compare_edges.py` | 0 |
| Generator rerun | the commands of §III.4 | 0 |
| Forbidden tokens | the scans of §III.8 | 0 hits |
| Dossier hashes | `sha256sum -c` on the 38 lines of §17 | 0 |
| Paper | `SOURCE_DATE_EPOCH=1796860800 <tectonic> --only-cached --untrusted --keep-logs --outdir <dir> paper.tex` | 0 (§III.12) |

## III.6 Fresh build (pinned toolchain, empty build directory)

The tree is a `git archive` export of `lean/` at `88d523db9`, in `<scratch>/t3/fresh3/lean`. Its 370 tracked files are blob-identical to the commit: `git hash-object` was compared with `git ls-tree -r 88d523db9 lean`, giving 0 mismatches, and there were no other files outside `.lake`. The dependency packages were copied into `.lake/packages` at the revisions pinned in `lean/lake-manifest.json`; all nine revisions match. Mathlib is `56a005855ea17e0b0958f73ec801ae140b0a1679`. The packages were used as prebuilt, and Mathlib was not rebuilt. `.lake/build` was **absent** at the start; the log's first line is `start 2026-12-11T03:58:37Z; build dir present: none`. The toolchain is `leanprover/lean4:v4.35.0`.

The procedure is that of §8:
- one `lake build +<module>` per module of `Main`'s local import closure, now 261 modules in topological order (`<scratch>/t3/main-deps-order3.txt`);
- then `lake build +Main`;
- then the default target, `lake build`.

The relative order of the 236 modules of §II.5 is unchanged. The 25 new modules form one block, after `TwoDegreeFour46` and before `Residual`.

**All 263 invocations exited 0** (2026-12-11T03:58:37Z → 2026-12-11T04:27:11Z; summed wall time 28.5 min). The peak resident set was 11,949 MiB, at `MathProofs.Erdos86.NonOdd682`. The final summary line is `ALL_EXIT=0 end 2026-12-11T04:27:11Z`.

The 38 modules and the final targets:

| # | Module | Exit | Wall (s) | Max RSS (MiB) |
|---:|---|---:|---:|---:|
| 151 | `MathProofs.ErdosGyarfas.DiameterFour.Basic` | 0 | 1.9 | 1,929 |
| 152 | `MathProofs.ErdosGyarfas.DiameterFour.Statements` | 0 | 1.8 | 1,907 |
| 153 | `MathProofs.ErdosGyarfas.DiameterFour.Layers` | 0 | 1.9 | 1,933 |
| 154 | `MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking` | 0 | 2.1 | 1,798 |
| 155 | `MathProofs.ErdosGyarfas.DiameterFour.RadiusThree` | 0 | 3.8 | 2,165 |
| 156 | `MathProofs.ErdosGyarfas.DiameterFour.Reduction` | 0 | 2.2 | 2,003 |
| 157 | `MathProofs.ErdosGyarfas.DiameterFour.Deficit` | 0 | 2.1 | 1,954 |
| 158 | `MathProofs.ErdosGyarfas.DiameterFour.Rooted` | 0 | 2.4 | 1,970 |
| 159 | `MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar` | 0 | 3.1 | 2,033 |
| 160 | `MathProofs.ErdosGyarfas.DiameterFour.TwoHubs` | 0 | 2.7 | 1,975 |
| 161 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46` | 0 | 2.6 | 1,990 |
| 162 | `MathProofs.ErdosGyarfas.DiameterFour.Completion` | 0 | 2.2 | 1,984 |
| 163 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Charts` | 0 | 2.0 | 1,912 |
| 164 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Basic` | 0 | 2.5 | 1,989 |
| 165 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows00` | 0 | 3.9 | 2,030 |
| 166 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows01` | 0 | 5.6 | 2,172 |
| 167 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows02` | 0 | 3.5 | 2,048 |
| 168 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows03` | 0 | 3.0 | 2,033 |
| 169 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows04` | 0 | 3.4 | 2,022 |
| 170 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows05` | 0 | 3.6 | 2,020 |
| 171 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows06` | 0 | 2.9 | 1,998 |
| 172 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows07` | 0 | 3.0 | 2,000 |
| 173 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows08` | 0 | 3.0 | 2,007 |
| 174 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows09` | 0 | 2.6 | 1,961 |
| 175 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.All` | 0 | 2.0 | 1,958 |
| 176 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseA` | 0 | 4.5 | 2,124 |
| 177 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.Rows00` | 0 | 12.6 | 2,363 |
| 178 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.All` | 0 | 1.8 | 1,938 |
| 179 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.Rows00` | 0 | 2.1 | 1,935 |
| 180 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.All` | 0 | 1.8 | 1,936 |
| 181 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.Rows00` | 0 | 2.2 | 1,966 |
| 182 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.All` | 0 | 1.9 | 1,933 |
| 183 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.Rows00` | 0 | 2.2 | 1,962 |
| 184 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.All` | 0 | 1.8 | 1,931 |
| 185 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseB` | 0 | 7.2 | 2,399 |
| 186 | `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44` | 0 | 1.8 | 1,949 |
| 187 | `MathProofs.ErdosGyarfas.DiameterFour.Residual` | 0 | 2.1 | 2,011 |
| 188 | `MathProofs.ErdosGyarfas.DiameterFour` | 0 | 1.9 | 1,963 |
| — | `+Main` | 0 | 6.6 | 7,049 |
| — | default target (`lake build`) | 0 | 11.4 | 1,476 |

The default target's last lines:

```text
✔ [18601/18602] Built Mathproofs.MatrixExponent.Network:c.o (835ms)
✔ [18602/18602] Built mathproofs:exe (3.3s)
Build completed successfully (18602 jobs).
```

The job count is that of §II.5 plus 50: two jobs (the module and its `:c.o` object) for each of the 25 new modules.

The build log has the same two kinds of message from other code as in §§8 and II.5:
- Lake's repository-wide module-system hint, in 3,075 lines. It is printed for every module that imports Mathlib directly. Among the diameter-four files these are `Basic`, `NonBacktracking`, `Layers` and `Deficit`, as in Part II, and now also `TwoDegreeFour44/CaseA` and the five `Chart*.All`, which import `Mathlib.Tactic.IntervalCases`.
- 2,717 further warning lines, from the same 33 files as in §II.5. The count and the list of files are identical. All are in modules that master already contains.

None of the 2,717 lines comes from a diameter-four file. §III.7 compiles those files with warnings as errors.

## III.7 Warnings as errors

The command of §9, in the fresh tree of §III.6:

```sh
cd <scratch>/t3/fresh3/lean
lake env lean -DwarningAsError=true <file>
```

| File | Exit | Output |
|---|---:|---|
| `DiameterFour/Basic.lean` | 0 | none |
| `DiameterFour/Statements.lean` | 0 | none |
| `DiameterFour/Layers.lean` | 0 | none |
| `DiameterFour/NonBacktracking.lean` | 0 | none |
| `DiameterFour/RadiusThree.lean` | 0 | none |
| `DiameterFour/Reduction.lean` | 0 | none |
| `DiameterFour/Deficit.lean` | 0 | none |
| `DiameterFour/Rooted.lean` | 0 | none |
| `DiameterFour/SingleHubFar.lean` | 0 | none |
| `DiameterFour/TwoHubs.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour46.lean` | 0 | none |
| `DiameterFour/Completion.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/Charts.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/Basic.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartA/Rows00.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartA/Rows01.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartA/Rows02.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartA/Rows03.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartA/Rows04.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartA/Rows05.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartA/Rows06.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartA/Rows07.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartA/Rows08.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartA/Rows09.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartA/All.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/CaseA.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartB1h/Rows00.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartB1h/All.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartB1s/Rows00.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartB1s/All.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartB2s/Rows00.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartB2s/All.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartB2c/Rows00.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/ChartB2c/All.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44/CaseB.lean` | 0 | none |
| `DiameterFour/TwoDegreeFour44.lean` | 0 | none |
| `DiameterFour/Residual.lean` | 0 | none |
| `DiameterFour.lean` | 0 | none |

## III.8 Forbidden-token scan

On the 38 files at `88d523db9` (the fresh export), with the two scans of §II.7. Here `decide` has its own scan, because the certificate modules use it.

```sh
cd <scratch>/t3/fresh3/lean
F="<the 38 files>"
grep -nwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial|elab|syntax|run_cmd|initialize|debug" $F
grep -nE "sorryAx|ofReduceBool|skipKernelTC|set_option|Lean\.Elab|Lean\.Meta|@\[" $F
```

Both outputs are empty and both exit codes are 1, meaning no match. So there is no `native_decide`, no `set_option` and no attribute.

`decide` occurs in three forms in the 38 files:
- `by decide +kernel`, once in each of the 249 row theorems: 24 in each of `ChartA.Rows00`–`Rows08`, 15 in `ChartA.Rows09`, 8 in each of `ChartB1h.Rows00` and `ChartB1s.Rows00`, and 1 in each of `ChartB2s.Rows00` and `ChartB2c.Rows00`. The words `decide +kernel` also occur once each in the docstrings of `Completion.lean` and `DiameterFour.lean`.
- `by decide`, 341 times: 67 in `CaseA.lean` and 274 in `CaseB.lean`. Each proves a fact about the fixed chart data:
  - 336 prove that a given pair is an edge of the chart, `(i, j) ∈ E ∨ (j, i) ∈ E`, inside `⟨j, by decide, rfl⟩`;
  - the other five prove `hErange`: every edge of a chart has both labels below 44.

  The kernel checks these proofs too.
- `decide (…)`, in `Completion.lean`: the Boolean value of a proposition, in the statements of three bit lemmas (`tb_one_shiftLeft`, `tb_fullM`, `pb_addPair`). These are terms, not tactics.

The certificate definitions `r_p_q_c` are `noncomputable`, so no code is generated for them. `check` and most of its helpers in `Completion.lean` are `noncomputable` too: they are written with the recursors `Cert.rec`, `List.rec` and `Nat.rec`, which the code generator does not support. Only the kernel evaluates them. The new modules define no `macro`, `syntax` or `notation`; the tactic macros are those of Parts I and II.

## III.9 `#print axioms` and the constant sweep

`AxiomAudit140c.lean` (Appendix E) was compiled in the fresh tree:

```sh
cd <scratch>/t3/fresh3/lean
lake env lean <scratch>/t3/audit3/AxiomAudit140c.lean
```

It exits 0. Its 19 `example`s type-check at universe 0: the 16 of Appendix C, and three for this tranche's bridge theorems. Each `example` has exactly the type of its implication between the statement propositions.

The Part I and Part II audits (Appendices A and C) were rerun in the same tree, and both exit 0. Their output differs from §II.8 only in the sweep lines of the two modules that grew, and in the totals:
- `Statements`: 15 → 16 constants (`TwoDegreeFourResidualGap42`);
- `Residual`: 27 → 32. The new constants are the four theorems and one auxiliary proof term, `card_le_42_of_two_degree_four._proof_1_1`; Part I's sweep does not include `Residual`.
- The totals become 640 in the Part I audit and 1,146 in the Part II audit.

The `#print` output for the 15 propositions of Parts I and II is byte-identical to §II.8.

**New statements, verbatim.**

```text
def MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourResidualGap42.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 →
    h ≠ k →
      G.degree h = 4 →
        G.degree k = 4 →
          (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → ¬G.Adj h k → Fintype.card V = 42 → HasDyadicCycle G
@TwoDegreeFour44.false_of_44 : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj]
  {h k : V},
  DiamLE G 4 →
    h ≠ k →
      G.degree h = 4 →
        G.degree k = 4 →
          (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
            ¬G.Adj h k → ¬HasCycleOfLength G 4 → ¬HasCycleOfLength G 8 → Fintype.card V = 44 → False
@card_le_42_of_two_degree_four : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj],
  DiamLE G 4 →
    ∀ {h k : V},
      h ≠ k →
        G.degree h = 4 →
          G.degree k = 4 →
            (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
              ¬G.Adj h k → ¬HasCycleOfLength G 4 → ¬HasCycleOfLength G 8 → Fintype.card V ≤ 42
@Completion.check_sound : ∀ {n : ℕ} {R : List (ℕ × ℕ × ℕ)} {ex : List (ℕ × ℕ)},
  (∀ st ∈ R, Completion.Refuted n ex st) →
    ∀ (c : Completion.Cert) (P A S : ℕ), Completion.check n R ex c P A S = true → Completion.Refuted n ex (P, A, S)
structure MathProofs.ErdosGyarfas.DiameterFour.Completion.IsCompletion {n : ℕ} (ex : List (ℕ × ℕ))
  (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : Prop
number of parameters: 4
fields:
  MathProofs.ErdosGyarfas.DiameterFour.Completion.IsCompletion.degree : ∀ (u : Fin n),
      H.degree u = Completion.degOf ex ↑u
  MathProofs.ErdosGyarfas.DiameterFour.Completion.IsCompletion.no4 : ¬HasCycleOfLength H 4
  MathProofs.ErdosGyarfas.DiameterFour.Completion.IsCompletion.no8 : ¬HasCycleOfLength H 8
  MathProofs.ErdosGyarfas.DiameterFour.Completion.IsCompletion.diam : DiamLE H 4
constructor:
  MathProofs.ErdosGyarfas.DiameterFour.Completion.IsCompletion.mk {n : ℕ} {ex : List (ℕ × ℕ)} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (degree : ∀ (u : Fin n), H.degree u = Completion.degOf ex ↑u) (no4 : ¬HasCycleOfLength H 4)
    (no8 : ¬HasCycleOfLength H 8) (diam : DiamLE H 4) : Completion.IsCompletion ex H
def MathProofs.ErdosGyarfas.DiameterFour.Completion.Refuted : ℕ → List (ℕ × ℕ) → ℕ × ℕ × ℕ → Prop :=
fun n ex st =>
  ∀ (H : SimpleGraph (Fin n)) [inst : DecidableRel H.Adj],
    Completion.IsCompletion ex H → Completion.Inv H st.1 st.2.1 st.2.2 → False
```

**Axioms of the main new theorems.**

```text
'MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.false_of_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.card_le_42_of_two_degree_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.twoDegreeFourResidualGap_of_42' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.twoDegreeFourTheorem_of_small_residual42' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.twoDegreeFourTheorem_of_residual42' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.Completion.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**The sweep.** For every constant of the 38 modules, `Lean.collectAxioms`:

```text
MathProofs.ErdosGyarfas.DiameterFour.Basic: 35 constants (theorems 32, defs 3, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Statements: 16 constants (theorems 0, defs 16, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Layers: 37 constants (theorems 35, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking: 57 constants (theorems 49, defs 8, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.RadiusThree: 437 constants (theorems 420, defs 14, axioms 0, opaques 0, other 3; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Reduction: 58 constants (theorems 58, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Deficit: 46 constants (theorems 43, defs 3, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Rooted: 95 constants (theorems 91, defs 4, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar: 173 constants (theorems 167, defs 3, axioms 0, opaques 0, other 3; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoHubs: 45 constants (theorems 45, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46: 115 constants (theorems 109, defs 3, axioms 0, opaques 0, other 3; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Completion: 203 constants (theorems 132, defs 56, axioms 0, opaques 0, other 15; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Charts: 8 constants (theorems 0, defs 8, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = []; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Basic: 132 constants (theorems 126, defs 3, axioms 0, opaques 0, other 3; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows00: 72 constants (theorems 48, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows01: 72 constants (theorems 48, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows02: 72 constants (theorems 48, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows03: 72 constants (theorems 48, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows04: 72 constants (theorems 48, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows05: 72 constants (theorems 48, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows06: 72 constants (theorems 48, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows07: 72 constants (theorems 48, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows08: 72 constants (theorems 48, defs 24, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows09: 45 constants (theorems 30, defs 15, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.All: 2 constants (theorems 2, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseA: 80 constants (theorems 79, defs 1, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.Rows00: 24 constants (theorems 16, defs 8, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.All: 1 constants (theorems 1, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.Rows00: 24 constants (theorems 16, defs 8, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.All: 1 constants (theorems 1, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.Rows00: 3 constants (theorems 2, defs 1, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.All: 1 constants (theorems 1, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.Rows00: 3 constants (theorems 2, defs 1, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.All: 1 constants (theorems 1, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseB: 168 constants (theorems 166, defs 2, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44: 1 constants (theorems 1, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour.Residual: 32 constants (theorems 32, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = [Quot.sound,
 Classical.choice,
 propext]; non-standard = 0 []
MathProofs.ErdosGyarfas.DiameterFour: 0 constants (theorems 0, defs 0, axioms 0, opaques 0, other 0; unsafe 0, partial 0); axiom union = []; non-standard = 0 []
total constants swept: 2491; axiom union = [Quot.sound, Classical.choice, propext]; non-standard = 0
```

No constant depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. In particular none depends on `sorryAx` or `Lean.ofReduceBool`. There are no `axiom` declarations, no `opaque` constants, and no `unsafe` or `partial` definitions.

The "other" constants are inductive types with their constructors and recursors:
- the structure `Hyp` in each of `RadiusThree`, `SingleHubFar`, `TwoDegreeFour46` and `TwoDegreeFour44.Basic` (three constants each);
- in `Completion`, the inductive type `Cert` with its seven constructors and recursor (nine), and the structures `IsCompletion` and `Inv` (three each).

A `Rows` module with r rows has r definitions, the certificates `r_p_q_c`, and 2r theorems. These are the row theorems `r_p_q` and, for each, an auxiliary theorem `r_p_q._proof_1_1` that the elaborator abstracts from its proof.

## III.10 `leanchecker` replay

The binary was run as in §§12 and II.9: once per module, in the fresh tree, under the same 12 GiB memory cap. Two names were left out because they are prefixes of other modules' names: `MathProofs.ErdosGyarfas.DiameterFour` (all 37 others) and `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44` (its 23 submodules). On such a name the binary replays every module under it in parallel (§II.9). Both modules are replayed exactly below.

| Module | Exit | Wall (s) | Max RSS (MiB) | Output |
|---|---:|---:|---:|---|
| `MathProofs.ErdosGyarfas.DiameterFour.Basic` | 0 | 2.47 | 1,636 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Statements` | 0 | 2.48 | 1,631 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Layers` | 0 | 2.59 | 1,636 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking` | 0 | 2.51 | 1,474 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.RadiusThree` | 0 | 3.29 | 1,680 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Reduction` | 0 | 2.63 | 1,678 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Deficit` | 0 | 2.59 | 1,647 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Rooted` | 0 | 2.70 | 1,638 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar` | 0 | 3.19 | 1,651 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoHubs` | 0 | 3.15 | 1,656 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46` | 0 | 3.12 | 1,647 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Completion` | 0 | 2.71 | 1,637 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Charts` | 0 | 2.44 | 1,633 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Basic` | 0 | 2.82 | 1,644 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows00` | 0 | 3.78 | 1,667 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows01` | 0 | 5.00 | 1,753 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows02` | 0 | 3.58 | 1,676 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows03` | 0 | 3.29 | 1,681 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows04` | 0 | 3.40 | 1,676 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows05` | 0 | 3.53 | 1,669 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows06` | 0 | 3.14 | 1,649 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows07` | 0 | 3.04 | 1,649 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows08` | 0 | 3.14 | 1,649 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows09` | 0 | 2.89 | 1,649 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.All` | 0 | 2.53 | 1,664 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseA` | 0 | 3.20 | 1,745 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.Rows00` | 0 | 8.92 | 1,839 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.All` | 0 | 2.57 | 1,656 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.Rows00` | 0 | 2.65 | 1,647 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.All` | 0 | 2.48 | 1,656 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.Rows00` | 0 | 2.62 | 1,694 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.All` | 0 | 2.55 | 1,656 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.Rows00` | 0 | 2.71 | 1,691 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.All` | 0 | 2.58 | 1,656 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseB` | 0 | 4.17 | 1,812 | none |
| `MathProofs.ErdosGyarfas.DiameterFour.Residual` | 0 | 2.55 | 1,693 | none |

**Exact replay.** `CheckAll.lean` is that of Appendix D, with its `#eval` line naming the 38 modules (Appendix F). It calls `replayFromImports` on each of them, one after another.

```sh
cd <scratch>/t3/fresh3/lean
systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 /usr/bin/time -f "wall=%e s maxrss=%M KB" \
  timeout 1800 lake env lean <scratch>/t3/lc3/CheckAll.lean
```

```text
replayed MathProofs.ErdosGyarfas.DiameterFour.Basic: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Statements: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Layers: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.RadiusThree: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Reduction: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Deficit: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Rooted: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoHubs: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Completion: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Charts: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Basic: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows00: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows01: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows02: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows03: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows04: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows05: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows06: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows07: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows08: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows09: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.All: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseA: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.Rows00: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.All: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.Rows00: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.All: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.Rows00: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.All: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.Rows00: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.All: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseB: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Residual: ok
replayed MathProofs.ErdosGyarfas.DiameterFour: ok
wall=48.27 s maxrss=2591004 KB
exit=0
```

All 38 modules pass, including the umbrella and `…TwoDegreeFour44`, with a peak of 2,530 MiB. The replay sends every declaration through the kernel again, so the kernel evaluates the checker on all 249 certificates again.

**Negative controls.** The binary on a module that does not exist:

```text
uncaught exception: Could not find any oleans for: MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist
Command exited with non-zero status 1
wall=2.10 s maxrss=817348 KB
exit=1
```

`CheckMissing.lean` is `CheckAll.lean` naming only that module:

```text
<scratch>/t3/lc3/CheckMissing.lean:13:0: error: object file '<scratch>/t3/fresh3/lean/.lake/build/lib/lean/MathProofs/ErdosGyarfas/DiameterFour/DoesNotExist.olean' of module MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist does not exist
Command exited with non-zero status 1
wall=0.72 s maxrss=829600 KB
exit=1
```

## III.11 CI

The workflow is "Lean Action CI", as in §13.

| Head | Event | Run | Result | Created → updated (UTC) |
|---|---|---|---|---|
| `88d523db9` (Lean) | push | 48709623882 | success | 2026-12-11 03:57:26 → 04:16:27 |
| `88d523db9` | pull_request | 48709627894 | success | 2026-12-11 03:57:28 → 04:21:29 |

The logs of both runs show all 38 modules being compiled, not restored from cache. Each has a `Built` line for every one of the 38 modules, for example:
- run 48709623882: `Built MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.Rows00 (31s)`;
- run 48709627894: `Built MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.Rows00 (39s)`.

Both end with `Build completed successfully (18602 jobs)`, the job count of the fresh build (§III.6). The commit that adds this Part III changes no Lean file. Its CI is reported with the lane's final status, not here.

## III.12 Paper

The preprint keeps its folder, `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/`, its title and its three files. All three were revised:
- `paper.tex`, sha256 `9d10a4280ea6d4406b2e5164220c80efa03dee1f70ac7834506a4bf400fd9e62`;
- `paper.pdf`, sha256 `0cb744aef4a75d54a1e0024b60c64d837daf072131ea9904374a936b50eb1ccf`;
- `README.md`.

The build command is that of §15. Tectonic 0.17.0 ran offline from its cached bundle, and the build exited 0. The captured stdout covers every TeX pass and contains no warning: no overfull or underfull box, and no undefined reference or citation.

The PDF has 17 pages, made by `xdvipdfmx`. All 20 fonts are embedded Latin Modern Type 1C subsets. A second build into a new directory gave a byte-identical PDF. Every page was rendered at 70 dpi with `pdftoppm` and inspected.

The paper claims exactly what Lean proves. Changes from Part II:
- The abstract and the status table add order 44 in T and give the bound 42.
- §2: Definition 2.6 adds `TwoDegreeFourResidualGap42`.
- §8 is new: Theorem 8.1 (`TwoDegreeFour44.false_of_44`) and Corollary 8.2 (`card_le_42_of_two_degree_four`). It describes the charts, the certificates, the checker and its soundness, and the case analysis, step by step with the Lean names. It ends with the comparison with the dossier's search.
- §9: Theorem 9.3 gains part (4): `twoDegreeFourResidualGap_of_42`, `twoDegreeFourTheorem_of_small_residual42` and `twoDegreeFourTheorem_of_residual42`.
- §10: the module table adds `Completion` and `TwoDegreeFour44`. The text gives the 38 modules and the 2,491 constants. It says where `decide +kernel` and plain `decide` are used.
- §11: T's residual case is order 42 only.

The paper states S, T and M as Lean propositions and says that they are not proved. It names the unproved inputs: the restrictions of Theorem 1.1 and the three residual propositions, with T at order 42. It makes no claim about the general conjecture and no priority claim.

The receipt checked that every Lean name in the new §8 and in Theorem 9.3(4) resolves in the fresh tree (`PaperNames.lean`, Appendix F; exit 0).

`CONTENTS.md` keeps the entry under "Additional preprints". It adds order 44 in T as **[PROVED]** and keeps the headline **[REDUCED]**, now with T at order 42. The preprint's `README.md` and `lean/docs/erdos-gyarfas-diameter-four-hubs.md` were updated to match. The scope document no longer says "no `decide +kernel`".

## III.13 Observations for the coordinator

1. **Closing the headline** now needs the four restrictions of Theorem 5.1 and three residual propositions: S at orders 41–44, T at order 42, and M at orders 41, 43 and 45 (§III.1).
2. **The certificate route works at this scale.** The 14 modules that hold the 249 rows and their 61,743 certificate nodes build in 53.6 s together in the fresh build, Lake's start-up for each module included (§III.6). They use the standard axioms only. `Completion.lean` does not depend on the order or the profile:
   - its completions have any order `n` and any degree targets (`degOf ex`);
   - the checker is generic in the chart.

   T at order 42 would need a written case analysis that ends in charts (§III.1), then certificates from a generator like `certgen.cpp`.
3. **`leanchecker` on a name that is a prefix of other modules' names** (here also `…TwoDegreeFour44`) replays all of them in parallel. Name only modules that prefix no other, or call `replayFromImports` as `CheckAll.lean` does (§III.10).

## III.14 Files (sha256)

**Files this tranche added or changed.**

| File | Change | sha256 |
|---|---|---|
| `lean/MathProofs/ErdosGyarfas/DiameterFour.lean` | modified, in `88d523db9` | `54fec6d2d1b3c11eaf5c21b2a3fc196c24bc4566f449b28af1ffca379a988700` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Residual.lean` | modified, in `88d523db9` | `060ac7467a219826e5ffab301b2c5f95d21838c2974770a48b5f92e7d7464abb` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Statements.lean` | modified, in `88d523db9` | `10d90ebba489278226b2de6d7386dffe5a67b3e2225db02adfc0e92ac020d327` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/Completion.lean` | added, in `88d523db9` | `1a13227e6a972ade2d47ad2bc7663525a926f933534d0400256223b34e813bb0` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44.lean` | added, in `88d523db9` | `d4b8ef8780b4a556603afb67863b5fc9c5b3dec821871f03af12d05c8642bf59` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/Basic.lean` | added, in `88d523db9` | `0b582ff5364e7f49fb7e9d62ed81322d6e5b835936a605adee9450b23942cf00` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/CaseA.lean` | added, in `88d523db9` | `54e4b30c1e7fbd84eb2c4fe635bfc5f6f6be0d2a9fc907a8934a644f9c771c18` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/CaseB.lean` | added, in `88d523db9` | `3fb863a9db4d7666f736ac02daab12a37253ef57297cdbcb830d9ccd336a2ac0` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartA/All.lean` | added, in `88d523db9` | `47e19979c9c2d803a53f3fe120c6c81044e152d617de3b8cb98babebce4a54f9` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartA/Rows00.lean` | added, in `88d523db9` | `16b7a3e63640a6a14ea4846e667f487fce890f49eedd5706ecbff3b423a7a3a0` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartA/Rows01.lean` | added, in `88d523db9` | `8e81394715b1a00640d3c22555443a2c0e246d1ee9161547006b282bffaea01e` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartA/Rows02.lean` | added, in `88d523db9` | `5d38d23f2f5350e6a670fe9f6a197a2e4873e97011964581aa61a9f06d73e03e` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartA/Rows03.lean` | added, in `88d523db9` | `02c970cfa676f78df7cbc67673736fd7ab2d3994899c5ade3a0f67652a54eb07` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartA/Rows04.lean` | added, in `88d523db9` | `97b345c479b168c23bf970f669fd81e830037213d1a2cac4a25e7ea4f28061c7` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartA/Rows05.lean` | added, in `88d523db9` | `1abd86e2c0e25c8ca77f154bcf75395359832c15c67da43bd8144bebfbd4352f` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartA/Rows06.lean` | added, in `88d523db9` | `5627af985f8d794a03faa88a2fd200d661e58ca565ec1c922d3d3cc9b9e60245` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartA/Rows07.lean` | added, in `88d523db9` | `1146c6cccb85fcd4a76f46fe2c3484dd5c1203227219a318729ef4fb0bf752c5` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartA/Rows08.lean` | added, in `88d523db9` | `2bad5533dfd878b6e119873f5a7ebe0e1973c6f3844565d3003fc9ffb4dfe759` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartA/Rows09.lean` | added, in `88d523db9` | `61010f94c93a5bee98059dd66bffe96167b87c39c47cffb1218dd1936086c768` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartB1h/All.lean` | added, in `88d523db9` | `8116fcbd9d78ec448d6eb3d8fe3636c3e045be514195c0894027825be75976bc` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartB1h/Rows00.lean` | added, in `88d523db9` | `83ac0199e6315aa9eab06ad33c3e5b29e5917f4df7f84dd2a8f0a2dbf662265a` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartB1s/All.lean` | added, in `88d523db9` | `c7b49232e681b13ef8782466dbc9650a89155c89efb361021cf949a964bee2b8` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartB1s/Rows00.lean` | added, in `88d523db9` | `3804ffd4aff4eb35aecb71c3d1d675d584b4d662e385a964b27a1653e19b67d6` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartB2c/All.lean` | added, in `88d523db9` | `f944f9e3b898d800f4a327a5b13a36748c5b2d7b34528d353efe7b02e8262f2d` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartB2c/Rows00.lean` | added, in `88d523db9` | `4f45a88c82905fa73a9b356a9358e30fceab090b4b0bf3ea1a52dd24f01f47ed` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartB2s/All.lean` | added, in `88d523db9` | `ed4edf3f8ee9d771c26abdefc00c9663b98e1baae79efe5624a734ae8fac2f8f` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/ChartB2s/Rows00.lean` | added, in `88d523db9` | `596e2c86a36cdbad14c186b18998d858e74fa31c6f6e2192152f5b6dcf48ce65` |
| `lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44/Charts.lean` | added, in `88d523db9` | `7161d4dae801c0e39d4ab09a36dc3077230a288c0e7d682376734a6029ae535b` |
| `research/eg-diameter-four-hubs/two-degree-four/lean-certificate/README.md` | added, in `88d523db9` | `50d657a74674d15ac6a373a6069c916922d7f3bd959d27f3deea0640c5ae676d` |
| `research/eg-diameter-four-hubs/two-degree-four/lean-certificate/certgen.cpp` | added, in `88d523db9` | `17bf93be6f9309530dce0bfa249a06c72416bb97773cdef0b8cc184c89198173` |
| `lean/docs/erdos-gyarfas-diameter-four-hubs.md` | updated, with the receipt commit | `fcc738beb25ad9ca8b2e0fbde02ff4ce7fe7ef784d0eed1ddcc8c40c01bd2eee` |
| `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.tex` | revised, with the receipt commit | `9d10a4280ea6d4406b2e5164220c80efa03dee1f70ac7834506a4bf400fd9e62` |
| `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.pdf` | rebuilt, with the receipt commit | `0cb744aef4a75d54a1e0024b60c64d837daf072131ea9904374a936b50eb1ccf` |
| `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/README.md` | updated, with the receipt commit | `afd0a49d9eb92e0e23f86cf9927da4a3b025ed7aa92c60e02dc73145238a8134` |
| `CONTENTS.md` | one entry revised, with the receipt commit | `37ba094ca01f655c3f8b098bed552c79409a8d0adeddd711391149a878229cf2` |
| `VERIFY-140.md` | Part III appended, plus a one-line pointer under the title, with the receipt commit | — |

`lean/Mathproofs.lean` and the Part I and Part II modules other than `Statements.lean`, `Residual.lean` and `DiameterFour.lean` are unchanged since Part II; their sha256 values are those of §§17 and II.13. The dossier's 38 files are unchanged: all match the list of §17.

## Appendix E. `AxiomAudit140c.lean`

This file is not part of the PR. It was compiled with `lake env lean` in the fresh build tree (§III.9). Its sha256 is `79c5c506a16748e40c6b9bb18ea1d99b67428acc46869e005ebfdc56d6b8a98d`. It is `AxiomAudit140b.lean` (Appendix C) with three changes:
- the docstring says Part III;
- the block below is inserted before `run_cmd`;
- the sweep's module list names the 38 modules below.

```lean
-- Part III: order 44 in T, and the order-42 residual proposition.
example : TwoDegreeFourResidualGap42.{0} → TwoDegreeFourResidualGap.{0} :=
  twoDegreeFourResidualGap_of_42
example : TwoDegreeFourSmall.{0} → TwoDegreeFourAdjacent.{0} → TwoDegreeFourResidualGap42.{0} →
    TwoDegreeFourTheorem.{0} := twoDegreeFourTheorem_of_small_residual42
example : DucoffeDumitruOrder40.{0} → DucoffeDumitruCubic48.{0} →
    TwoDegreeFourResidualGap42.{0} → TwoDegreeFourTheorem.{0} := twoDegreeFourTheorem_of_residual42

#print TwoDegreeFourResidualGap42
#check @TwoDegreeFour44.false_of_44
#check @card_le_42_of_two_degree_four
#check @Completion.check_sound
#print Completion.IsCompletion
#print Completion.Refuted
#print axioms TwoDegreeFour44.false_of_44
#print axioms card_le_42_of_two_degree_four
#print axioms twoDegreeFourResidualGap_of_42
#print axioms twoDegreeFourTheorem_of_small_residual42
#print axioms twoDegreeFourTheorem_of_residual42
#print axioms Completion.check_sound
#print axioms TwoDegreeFour44.ChartA.refuted
#print axioms TwoDegreeFour44.ChartB1h.refuted
#print axioms TwoDegreeFour44.ChartB1s.refuted
#print axioms TwoDegreeFour44.ChartB2s.refuted
#print axioms TwoDegreeFour44.ChartB2c.refuted
```

```lean
  let mods : List Name := [`MathProofs.ErdosGyarfas.DiameterFour.Basic,
    `MathProofs.ErdosGyarfas.DiameterFour.Statements,
    `MathProofs.ErdosGyarfas.DiameterFour.Layers,
    `MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking,
    `MathProofs.ErdosGyarfas.DiameterFour.RadiusThree,
    `MathProofs.ErdosGyarfas.DiameterFour.Reduction,
    `MathProofs.ErdosGyarfas.DiameterFour.Deficit,
    `MathProofs.ErdosGyarfas.DiameterFour.Rooted,
    `MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoHubs,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46,
    `MathProofs.ErdosGyarfas.DiameterFour.Completion,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Charts,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Basic,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows00,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows01,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows02,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows03,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows04,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows05,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows06,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows07,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows08,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows09,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.All,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseA,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.Rows00,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.All,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.Rows00,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.All,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.Rows00,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.All,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.Rows00,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.All,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseB,
    `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44,
    `MathProofs.ErdosGyarfas.DiameterFour.Residual,
    `MathProofs.ErdosGyarfas.DiameterFour]
```

## Appendix F. `CheckAll.lean`, `PaperNames.lean`, `ChartEdges.lean`, `compare_edges.py`

These files are not part of the PR.

`<scratch>/t3/lc3/CheckAll.lean` (sha256 `50f8bbb463fde4d050c146fbbaa79ff1a4be6933c46e49cd50299396b6276cbc`) is Appendix D's file with this `#eval` line:

```lean
#eval checkExactly [`MathProofs.ErdosGyarfas.DiameterFour.Basic, `MathProofs.ErdosGyarfas.DiameterFour.Statements, `MathProofs.ErdosGyarfas.DiameterFour.Layers, `MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking, `MathProofs.ErdosGyarfas.DiameterFour.RadiusThree, `MathProofs.ErdosGyarfas.DiameterFour.Reduction, `MathProofs.ErdosGyarfas.DiameterFour.Deficit, `MathProofs.ErdosGyarfas.DiameterFour.Rooted, `MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar, `MathProofs.ErdosGyarfas.DiameterFour.TwoHubs, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46, `MathProofs.ErdosGyarfas.DiameterFour.Completion, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Charts, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Basic, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows00, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows01, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows02, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows03, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows04, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows05, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows06, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows07, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows08, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows09, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.All, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseA, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.Rows00, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1h.All, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.Rows00, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB1s.All, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.Rows00, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2s.All, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.Rows00, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartB2c.All, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.CaseB, `MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44, `MathProofs.ErdosGyarfas.DiameterFour.Residual, `MathProofs.ErdosGyarfas.DiameterFour]
```

`CheckMissing.lean` (sha256 `c5fb852f2209d38a516d9e81c061f7074969b57cafaff5a4803332bd262acea8`) is unchanged from Part II.

`<scratch>/t3/audit3/PaperNames.lean` (sha256 `4fe053a9ed8a0227d2107a7c056c9efc716b3070fc715307278a5f65efe40e9f`):

```lean
import MathProofs.ErdosGyarfas.DiameterFour

/-! Verification-lane check for PR #140, Part III (not part of the PR): every Lean name that the
paper's new Section 8 and Theorem 9.3(4) cite resolves, with the namespaces the paper assumes. -/

open MathProofs.ErdosGyarfas.DiameterFour
open MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44

#check @TwoDegreeFour44.false_of_44
#check @card_le_42_of_two_degree_four
#check @Completion.IsCompletion
#check @Completion.Refuted
#check @Completion.check
#check @Completion.check_sound
#check @Completion.bijective_of_labelling
#check @Completion.Cert.split
#check @Completion.Cert.sat
#check @Completion.Cert.cyc4
#check @Completion.Cert.cyc8
#check @Completion.Cert.deg
#check @Completion.Cert.far
#check @Completion.Cert.hole
#check @Hyp.false_of_chart_labels
#check @Hyp.identity
#check @even_horiz
#check @Hyp.exists_far_two_nbrs
#check @Hyp.false_of_t0
#check @fold
#check @Hyp.false_of_a1
#check @Hyp.false_of_a2
#check @Hyp.sees_hub
#check @Hyp.false_of_b1
#check @Hyp.deficits_of_one
#check @false_of_common_flat
#check @exists_flat_nbr
#check @Hyp.both_of_excess
#check @Hyp.false_of_b1_core
#check @Hyp.false_of_b2
#check @Hyp.deficits_of_both
#check @eq_of_horiz_four
#check @Hyp.false_of_b2_core
#check @Hyp.false_of_44
#check @twoDegreeFourResidualGap_of_42
#check @twoDegreeFourTheorem_of_small_residual42
#check @twoDegreeFourTheorem_of_residual42
#check @TwoDegreeFourResidualGap42
```

`<scratch>/t3/audit3/ChartEdges.lean` (sha256 `832f4dc485bdbd7ae70fcdbd25604f9922f9114603059922adec3ccb2f674619`):

```lean
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.Charts

/-! Verification-lane check for PR #140, Part III (not part of the PR): print the five charts'
edge lists, for comparison with the generator's copy (`PRINT_E=1 certgen CHART …`). -/

open MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44

#eval ChartA.E
#eval ChartB1h.E
#eval ChartB1s.E
#eval ChartB2s.E
#eval ChartB2c.E
```

`<scratch>/t3/audit3/compare_edges.py` (sha256 `26750046879c0762dc531875dc5f7bb1ebe976b0f428462fca989699cd294aeb`):

```python
"""Compare the charts' edge lists printed by Lean (#eval) with the generator's PRINT_E copy."""
import re, sys
lean_log, pe_dir = sys.argv[1], sys.argv[2]
pair = re.compile(r"\((\d+), (\d+)\)")
# `#eval` wraps a long list over several lines: take each bracketed block whole.
lean_lists = re.findall(r"\[\([^\]]*\]", open(lean_log).read())
charts = ['A', 'B1h', 'B1s', 'B2s', 'B2c']
assert len(lean_lists) == 5, len(lean_lists)
ok = True
for c, l in zip(charts, lean_lists):
    le = [tuple(map(int, m)) for m in pair.findall(l)]
    ge = [tuple(map(int, m)) for m in pair.findall(open(f"{pe_dir}/E-{c}.txt").read())]
    ls = {tuple(sorted(e)) for e in le}
    gs = {tuple(sorted(e)) for e in ge}
    same = ls == gs
    ok &= same and len(ls) == len(le) and len(gs) == len(ge)
    print(f"chart {c}: lean {len(le)} edges ({len(ls)} distinct), generator {len(ge)} ({len(gs)} distinct), "
          f"loops {sum(a == b for a, b in le)}, max label {max(max(e) for e in le)}, same set: {same}")
print("ALL_SAME" if ok else "MISMATCH")
sys.exit(0 if ok else 1)
```

---

# Part IV: fourth formalization tranche (math-formalize3-140)

**Verdict: PARTIAL (headline).** S, T and M are still not Lean theorems. This tranche integrates the preserved WIP snapshot `6c15c62f3` and proves in Lean the order-44 case of S, which the dossier settles only by enumeration (`single-hub/44.cpp`). With one hub of degree greater than three, all other vertices cubic, a vertex at distance four from the hub, and no C4 or C8, the order is not 44 (`SingleHub44.false_of_44`). The proof follows the dossier's classification into five labelled charts, whose 297 placement-and-degree rows are refuted by certificates that the Lean kernel checks.

So S's residual proposition shrinks from orders 41–44 to orders 41–43 (`SingleHubResidualGap43`). T's residual proposition remains at order 42, and M's at orders 41, 43 and 45. The four restrictions of Ducoffe–Dumitru Theorem 5.1 remain unproved inputs.

| Bar item | Result |
|---|---|
| Headline S/T/M unconditional | **Not met.** They are proved from the four restrictions of Theorem 5.1 and the three residual propositions (§IV.1). |
| Headline and prior hypotheses not weakened | **Met.** All 16 earlier proposition bodies are byte-identical (§IV.3). |
| Largest proved increment | Order 44 in S (`SingleHub44.false_of_44`), hence order at most 43 (`card_le_43_of_single_hub`), and `SingleHubResidualGap43` implies `SingleHubResidualGap`. |
| Fresh build, pinned toolchain, empty build directory | **Met.** 294 modules including `Main`, then `+Main`, then the default target: all 296 invocations exit 0, from an empty build directory (§IV.5). |
| No `sorry`, `admit` or `native_decide` | None in the 70 diameter-four files. All 546 T44/S44 certificate rows use `decide +kernel`, not compiled evaluation (§IV.7). |
| `#print axioms` | Only `propext`, `Classical.choice` and `Quot.sound`, for all 3,894 constants of the 70 modules (§IV.8). |
| `leanchecker` replay | All 70 modules pass sequential `replayFromImports`; the negative control fails as intended (§IV.9). |
| CI | Green on the Lean commit `9e56cdbc7`, push and pull_request. Both logs compile all 70 modules (§IV.11). |
| Paper PDF | `paper.pdf`: 19 pages, sha256 `36c5e4c8…` (§IV.12). |

**Run details**
- Lane: math-formalize3-140, on nibbles, 2026-12-10/11. The earlier Claude lane had been stopped by owner order; this tranche used no Claude lane.
- Start: PR head `803221806a8288db50f4e87c05beec4e58b595b3`; preserved WIP branch `lane/math-verify-140-wip-20261210` at `6c15c62f3894d6a2982e6c7aa6d9286fc7cdb6ca`, already the worktree HEAD and clean.
- Master remained `07cd3e281292b9e13387a5982d4298a4bdfb8d5c`, an ancestor of the PR head, so no merge was needed. It was checked again by `git ls-remote` before the final receipt.
- The WIP was validated and pushed to the PR at `6c15c62f3`. Lean commit: **`9e56cdbc7bcf83422054c56f23234bfe25584dff`**, "Prove a single hub at order 44 in Lean with kernel-checked certificates". The receipt, paper and documentation commit follows it and changes no Lean file.
- Builds ran one at a time. Free disk stayed above 460 GB, well over the 100 GB floor. The PR remains draft and was not merged.

## IV.1 The exact remaining gap

Lean proves, in `Residual.lean`:
- `singleHubResidualGap_of_43 : SingleHubResidualGap43 → SingleHubResidualGap`
- `singleHubTheorem_of_small_residual43 : SingleHubSmall → SingleHubResidualGap43 → SingleHubTheorem`
- `singleHubTheorem_of_residual43 : DucoffeDumitruOrder40 → SingleHubResidualGap43 → SingleHubTheorem`

The old bridges `singleHubGap_of_residual`, `singleHubTheorem_of_small_residual` and `singleHubTheorem_of_residual` remain proved with unchanged statements. The unproved inputs are now:

| Unproved input | Content | Settled outside Lean by |
|---|---|---|
| `SingleHubSmall`, `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent`, `MixedHubSmall` | The four restrictions of Theorem 5.1 used by the reductions | Theorem 5.1(1), and for adjacent hubs Theorem 5.1(3) |
| `SingleHubResidualGap43` | Claim S with a far hub, orders 41–43 | `single-hub/PROOF.md`: the remaining enumerations, including the fixed-C6, order-42, order-43 and order-41 charts |
| `TwoDegreeFourResidualGap42` | Claim T with nonadjacent hubs, order 42 | `two-degree-four/N42-N44-PROOF.md`: 1,253 search rows |
| `MixedHubResidualGap` | Claim M, orders 41, 43 and 45 | `mixed-hubs/PROOF.md`, `N43-PROOF.md`, `N41-ENUMERATION.md` |

The order-44 cases in S and T are proved in Lean. Closing the headline still needs the four external restrictions and these three residual propositions; no claim of an unconditional S/T/M theorem is made.

## IV.2 What is new in Lean

All paths below are under `lean/MathProofs/ErdosGyarfas/DiameterFour/`.

| Module | Lines | Content |
|---|---:|---|
| `ChartTree.lean` (WIP) | 35 | The common rooted tree, closed labels and layers. |
| `Climb.lean` (WIP) | 374 | Layer counting and climbing shared by both order-44 proofs. |
| `RootedTree.lean` (WIP) | 532 | Tree construction, covers, rim neighbours and automorphisms. |
| `SingleHubTree.lean` (WIP) | 234 | Far trees, hub parity and degree bound, fold labels and chart transfer. |
| `Completion.lean` | +9 | `degOf_one`, the degree target of one hub. |
| `SingleHub44.lean` (new) | 60 | **`SingleHub44.false_of_44`**, from the deficit split and the five chart cases. |
| `SingleHub44/Cases.lean` (new) | 329 | Tree normalization, `unique_horizontal`, hub degrees, chart AB. |
| `SingleHub44/CaseAC.lean` (new) | 172 | Chart AC. |
| `SingleHub44/CaseCs.lean` (new) | 171 | Chart Cs. |
| `SingleHub44/CaseCn.lean` (new) | 171 | Chart Cn. |
| `SingleHub44/CaseF.lean` (new) | 186 | Same-parent C4, complementary-parent C8 and chart F. |
| `SingleHub44/CaseFolds.lean` (new) | 98 | At most two parents per fold; the two-fold classification. |
| `SingleHub44/Charts.lean` (WIP) | 103 | The five charts AB, AC, Cs, Cn and F. |
| `SingleHub44/Chart*/Rows*.lean` and `Chart*/All.lean` (WIP, 20 modules) | 2,494 | The 297 generated certificates and their five assembly theorems. |
| `Statements.lean` | 198 | Adds `SingleHubResidualGap43`; the 16 earlier definitions are unchanged. |
| `Residual.lean` | 221 | Adds `card_le_43_of_single_hub`, the residual-43 bridge and the two headline implications. |

The order-44 deficit split is `horiz₃ + b₄ = 2`. One horizontal edge normalizes to AB, AC, Cs or Cn; otherwise two folds normalize to F. The two folds cannot have the same parent pair (C4) or complementary pairs (C8), so they share exactly one parent. The hub lies on the rim of branch C and has odd degree 5, 7, …, 21 by handshaking and `1 + 2D ≤ 44`.

## IV.3 Statement fidelity

A script extracted each earlier proposition from `def` through its following blank line at `803221806` and at the Lean commit. All 16 comparisons returned `same=True`: the three headline claims, the two Ducoffe–Dumitru propositions, the four restrictions, the three original gaps, the three original residuals, and `TwoDegreeFourResidualGap42`. No old proposition or bridge was weakened.

The new proposition, verbatim:

```text
def MathProofs.ErdosGyarfas.DiameterFour.SingleHubResidualGap43.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h : V),
  DiamLE G 4 →
    3 < G.degree h →
      (∀ (v : V), v ≠ h → G.degree v = 3) →
        (∃ x, G.dist h x = 4) → 41 ≤ Fintype.card V → Fintype.card V ≤ 43 → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8
```

The main new theorem:

```text
@SingleHub44.false_of_44 : ∀ {V : Type u_1} [inst : Fintype V] {G : SimpleGraph V} [inst_1 : DecidableRel G.Adj]
  {h : V},
  DiamLE G 4 →
    3 < G.degree h →
      (∀ (v : V), v ≠ h → G.degree v = 3) →
        ¬HasCycleOfLength G 4 → ¬HasCycleOfLength G 8 → (∃ x, G.dist h x = 4) → Fintype.card V = 44 → False
```

The audit's three examples type-check with exactly the bridge types of §IV.1. The transcription of Theorem 5.1 was not changed, so Part II's verbatim check against `main_3.tex` still applies.

## IV.4 Certificates and reproduction

The generator is now `research/eg-diameter-four-hubs/lean-certificate/certgen.cpp`, generalized from the two-hub generator to both profiles. Its sha256 is `c7c8577a356701dcddb3de9454dc2556964d34c8532460199b28faefa564ae31`. The common README records the commands and counts.

```sh
c++ -O2 -std=c++17 -Wall -Wextra research/eg-diameter-four-hubs/lean-certificate/certgen.cpp -o certgen
for c in A B1h B1s B2s B2c; do ./certgen $c out/Chart$c 24 4000 32; done
for c in AB AC Cs Cn F; do ./certgen S44-$c out/Chart$c 24 4000 32; done
```

The compile exits 0 with no warnings. Every generated module is byte-identical to the committed module (recursive `diff`, exit 0 for all 10 chart families). A separate Lean `#eval` comparison of all 10 chart edge lists against the generator's `PRINT_E` copies prints `ALL_SAME`, exit 0.

| Profile | Charts | Rows | Certificate nodes |
|---|---|---:|---:|
| Two degree-four hubs | A, B1h, B1s, B2s, B2c | 249 | 61,743 |
| Single hub | AB, AC, Cs, Cn, F | 297 | 56,389 |
| **Total** | 10 | **546** | **118,132** |

The single-hub chart totals are AB 72/9,752, AC 63/6,741, Cs 54/10,534, Cn 54/17,390 and F 54/11,972 (rows/nodes). These are exactly the 297 rows of `single-hub/44.cpp`. Every row in both profiles uses `check_sound (R := []) refuted_nil`; no certificate contains `hole`.

The dossier's unchanged replay also passes:

```sh
env LEAN=~/.elan/toolchains/leanprover--lean4---v4.27.0/bin/lean CXX=g++ \
  bash research/eg-diameter-four-hubs/replay.sh
```

It exits 0. Every source hash and enumeration output reports `OK`.

## IV.5 Fresh build (pinned toolchain, empty build directory)

The tree is a `git archive` export of `lean/` at `9e56cdbc7`, in `/tmp/math140-verify/fresh/lean`. All 402 tracked files are blob-identical to the commit (0 hash mismatches). The dependency packages were copied into `.lake/packages` at the revisions pinned in `lean/lake-manifest.json` and used as prebuilt; Mathlib was not rebuilt. `.lake/build` was absent at the start. The toolchain is `leanprover/lean4:v4.35.0`.

The procedure was:

```sh
cd /tmp/math140-verify/fresh/lean
while read -r m; do lake build "+$m" || exit 1; done < /tmp/math140-verify/main-deps-order.txt
lake build +Main
lake build
```

The dependency order contains 294 modules including `Main`, 70 of them diameter-four modules. **All 296 invocations exited 0** (2026-12-11T07:59:36Z → 08:29:49Z; summed wall time 1,810.82 s). The peak resident set was 12,254,660 KB. The final summary is:

```text
ALL_EXIT=0 INVOCATIONS=296 end 2026-12-11T08:29:49Z
```

The default target ends with:

```text
✔ [18666/18666] Built mathproofs:exe (3.3s)
Build completed successfully (18666 jobs).
```

## IV.6 Warnings as errors

Every one of the 70 diameter-four files was elaborated again in the fresh tree:

```sh
cd /tmp/math140-verify/fresh/lean
lake env lean -DwarningAsError=true <file>
```

**All 70 exited 0**, with no output. The final line is `ALL_WARNINGS_AS_ERRORS_EXIT=0 FILES=70`. The general module-system hints and pre-existing warnings elsewhere in the repository are not errors in this check; every diameter-four file itself is warning-free.

## IV.7 Forbidden-token scan

On the 70 files in the fresh export:

```sh
grep -nwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial|elab|syntax|run_cmd|initialize|debug" <70 files>
grep -nE "sorryAx|ofReduceBool|skipKernelTC|set_option|Lean\.Elab|Lean\.Meta|@\[" <70 files>
```

Both outputs are empty (no matches). There is no `sorry`, `admit`, `native_decide`, `sorryAx`, `Lean.ofReduceBool`, `set_option`, `axiom`, `opaque`, `unsafe` or `partial` declaration. The certificate rows and finite tree normalizations use `decide +kernel`; plain `decide` checks small finite facts. No compiled evaluation or extra trust mechanism is used.

## IV.8 `#print axioms` and the constant sweep

`AxiomAudit.lean` imports the umbrella and checks the three residual-43 bridges by examples. It exits 0. The main outputs are:

```text
'MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.false_of_44' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.card_le_43_of_single_hub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.singleHubResidualGap_of_43' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.singleHubTheorem_of_small_residual43' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathProofs.ErdosGyarfas.DiameterFour.singleHubTheorem_of_residual43' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

All five chart assembly theorems have the same three-axiom output. The sweep walks every constant of all 70 modules and calls `Lean.collectAxioms`:

```text
total constants swept: 3894; axiom union = [Quot.sound, Classical.choice, propext]; non-standard = 0
```

There are no nonstandard axioms, no `sorryAx`, no `Lean.ofReduceBool`, no `axiom` or `opaque` declarations, and no `unsafe` or `partial` definitions.

## IV.9 `leanchecker` replay

`CheckAll.lean` imports the toolchain's `LeanChecker` and calls its own `replayFromImports` on exactly the 70 named modules, sequentially. It was run under a 12 GiB memory cap:

```sh
cd /tmp/math140-verify/fresh/lean
systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 /usr/bin/time -f 'WALL=%e RSS_KB=%M' \
  timeout 1800 lake env lean /tmp/math140-verify/CheckAll.lean
```

It exits 0, with `WALL=84.19 RSS_KB=2627240`. Every line from `replayed MathProofs.ErdosGyarfas.DiameterFour.Basic: ok` through the following is present:

```text
replayed MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.CaseFolds: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.SingleHub44: ok
replayed MathProofs.ErdosGyarfas.DiameterFour.Residual: ok
replayed MathProofs.ErdosGyarfas.DiameterFour: ok
```

`CheckMissing.lean`, which names `MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist`, exits 1 as intended:

```text
error: object file '…/DiameterFour/DoesNotExist.olean' of module MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist does not exist
```

## IV.10 Commands

| Step | Command | Exit |
|---|---|---:|
| Worktree build | `lake build MathProofs.ErdosGyarfas.DiameterFour` | 0 (1347 jobs) |
| Generator build | `c++ -O2 -std=c++17 -Wall -Wextra …/certgen.cpp` | 0, no warnings |
| Generator regeneration | the 10 commands of §IV.4, then recursive `diff` | 0 for all 10 and all comparisons |
| Chart edge comparison | Lean `#eval` plus the comparison script | 0 (`ALL_SAME`) |
| Fresh export and hash check | `git archive HEAD lean`, 402 blob comparisons | 0 mismatches |
| Fresh sequential build | `/tmp/math140-verify/fresh_seq_build.sh` | 0 for all 296 invocations |
| Warnings as errors | `/tmp/math140-verify/warnings.sh` | 0 for all 70 files |
| Forbidden tokens | the two scans of §IV.7 | no matches |
| Axiom audit | `lake env lean /tmp/math140-verify/AxiomAudit.lean` | 0 |
| Exact kernel replay | the command of §IV.9 | 0 for all 70 modules |
| Replay negative control | `lake env lean /tmp/math140-verify/CheckMissing.lean` | 1, as intended |
| Dossier replay | the command of §IV.4 | 0 |
| Paper | the command of §IV.12, twice into fresh directories | 0; PDFs byte-identical |

## IV.11 CI

The workflow is "Lean Action CI", as in §13.

| Head | Event | Run | Result | Created → updated (UTC) |
|---|---|---|---|---|
| `9e56cdbc7` (Lean) | push | 48739829363 | success | 2026-12-11 07:51:49 → 08:12:57 |
| `9e56cdbc7` | pull_request | 48739835120 | success | 2026-12-11 07:51:51 → 08:11:49 |

Both logs contain 70 `Built MathProofs.ErdosGyarfas.DiameterFour…` module lines (and 70 corresponding object lines), including `SingleHub44.CaseFolds` and `SingleHub44.ChartF.Rows02`. Both end with `Build completed successfully (18666 jobs)`, the fresh build's job count. The receipt/documentation commit's CI is reported with the lane's final status.

## IV.12 Paper

The preprint keeps its folder, title and three files. It adds a single-hub order-44 section with the deficit split, the five charts, all 297 rows and the order-43 corollary. Its status table, residual definitions, reduction, module inventory and final gap now say S at orders 41–43, T at order 42 and M at orders 41, 43 and 45. `CONTENTS.md`, the preprint README and `lean/docs/erdos-gyarfas-diameter-four-hubs.md` match.

The PDF was built offline with Tectonic 0.17.0:

```sh
cd preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026
SOURCE_DATE_EPOCH=1796860800 <tectonic> --only-cached --untrusted --keep-logs --outdir <dir> paper.tex
```

The captured output contains no warnings: no overfull or underfull box, and no undefined reference or citation. Two builds into fresh directories gave byte-identical PDFs. The final file has **19 pages**, made by `xdvipdfmx`, sha256 **`36c5e4c87ee9d081fa6efafb8859c10c3b753057f0f6f7b3b0404febfef6a0b2`**. All 20 fonts are embedded Latin Modern Type 1C subsets. Every page was rendered at 70 dpi and inspected; the crowded module-table rows were split and rebuilt before the final inspection.

The paper states S, T and M as Lean propositions and says explicitly that they are not proved. It names the four external restrictions and the three residual propositions. It makes no general-conjecture or priority claim.

## IV.13 Files and remaining observations

The Lean commit adds six case-analysis modules and changes seven other Lean files, for 13 changed files (1,297 insertions, 51 deletions). Together with the integrated WIP, the branch adds the shared tree infrastructure and the 20 single-hub certificate modules. The generator README is updated for both profiles.

The remaining mathematical gaps are strictly smaller than at the start: S needs only orders 41–43 rather than 41–44; T needs only 42; M is unchanged at 41, 43 and 45. The four Theorem-5.1 restrictions are untouched. No attempt is made to hide those gaps behind the new certificates or to treat the dossier's remaining C++ searches as Lean proofs.

# Part V: fifth formalization tranche (math-formalize4-140)

**Verdict: PARTIAL (headline).** S, T and M are still not Lean theorems. This tranche proves in
Lean the case "some far vertex lies on a `C₆`, root there" of `single-hub/PROOF.md` at order
`42`: with one hub of degree greater than three, all other vertices cubic, no `C₄` and no
`C₈`, no vertex at distance four from the hub lies on a `C₆` (`Residual.no_far_c6_of_42`), or
equivalently no vertex of layer three of a far root has two parents
(`SingleHubHex42.false_of_42`). The proof is one chart, the merged labelled tree with its 21 rim
labels, whose 168 rows are refuted by certificates that the Lean kernel checks.

So S's residual proposition carries one more explicit hypothesis: `SingleHubResidualGap42NoFarC6`
is S with a far hub at orders 41–42 under the absence of a far `C₆` at order 42, and it implies
`SingleHubResidualGap42`. The no-far-`C₆` cases of S at orders 41 and 42 (two horizontal edges,
one horizontal edge with folds), T at order 42 and M at orders 41, 43 and 45 remain enumeration.
The four restrictions of Ducoffe–Dumitru Theorem 5.1 remain unproved inputs.

| Bar item | Result |
|---|---|
| Headline S/T/M unconditional | **Not met.** They are proved from the four restrictions of Theorem 5.1 and the three residual propositions (§V.1). |
| Headline and prior hypotheses not weakened | **Met.** All 18 propositions of the tranche's start are byte-identical (§V.3). |
| Largest proved increment | The far-`C₆` case of S at order 42 (`SingleHubHex42.false_of_42`, `Residual.no_far_c6_of_42`); `SingleHubResidualGap42NoFarC6` implies `SingleHubResidualGap42`. |
| Gap restated as a strictly smaller explicit hypothesis | **Met.** `SingleHubResidualGap42NoFarC6`, verbatim in §V.3. |
| Fresh build, pinned toolchain, empty build directory | **Met.** 600 modules including `Main`, then `Main`, then the default target: all 602 invocations exit 0 from an empty build directory (§V.5). |
| No `sorry`, `admit` or `native_decide` | None in the 376 diameter-four files (§V.7). |
| `#print axioms` | Only `propext`, `Classical.choice` and `Quot.sound`: for the nine new theorems, and in the sweep over all 16,479 constants of the 376 modules (§V.8). |
| `leanchecker` replay | All 376 modules pass sequential `replayFromImports`; the negative control fails as intended (§V.9). |
| CI | Green on `3847f7bc7`, `6cf296ae9` and `c1083db69`, push and pull_request (§V.11). The final Lean commit `3382d45b9` is first built by the CI of the receipt commit. |
| Paper PDF | `paper.pdf`: 22 pages, sha256 `cef67523…549` (§V.12). |

**Run details**
- Lane: math-formalize4-140, on nibbles, 2026-12-11. Start: PR head `ece754662`, two unpushed
  commits of the earlier lane on top (`4d569280e`, `3847f7bc7`).
- Target 1: `origin/master` stayed at `07cd3e281`, the merge base, so no merge was needed; checked
  again by `git ls-remote` before this receipt.
- `3847f7bc7` was pushed and its CI confirmed (§V.11), then the tranche continued.
- Lean commits: **`5b3a09e8a11bf5e0d8ba51a481b662886586ae30`** (the order-42 chart and certificates,
  `false_of_42`), **`c1083db69ac7dd059ad1d71b3c79844c0756b9b5`** (`surplus_of_c6` and the residual
  bridges) and **`3382d45b9aecea3954c86f881e73f92ac9fa793f`** (a one-line simplification in
  `surplus_of_c6`). The receipt commit follows them and changes no Lean file.
- **Two agents wrote this worktree.** The earlier lane resumed during this tranche and worked in
  the same checkout: it committed the uncommitted working tree as `5b3a09e8a` with documentation
  and preprint edits of its own, committed `7614313cb`, made the one-line change `3382d45b9`, and
  launched the fresh sequential build and the warnings and axiom runs recorded below before
  stopping. Everything of theirs used here was checked against the committed tree; each item says
  which lane produced it. For a period both lanes built into the same `.lake` directory, which
  made one elaboration fail spuriously in the incremental build; the clean export compiles the
  same file.
- Builds ran one at a time after that. Free disk stayed above 430 GB. The PR remains draft and was
  not merged.

## V.1 The exact remaining gap

Lean proves, in `Residual.lean`:
- `no_far_c6_of_42`: at order 42, with no `C₄` and `C₈`, no vertex at distance four from the hub lies on a `C₆`;
- `singleHubResidualGap_of_no_far_c6 : SingleHubResidualGap42NoFarC6 → SingleHubResidualGap42`;
- `singleHubTheorem_of_small_no_far_c6` and `singleHubTheorem_of_no_far_c6`.

The bridges of Parts III and IV are unchanged. The unproved inputs are now:

| Unproved input | Content | Settled outside Lean by |
|---|---|---|
| `SingleHubSmall`, `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent`, `MixedHubSmall` | The four restrictions of Theorem 5.1 used by the reductions | Theorem 5.1(1), and for adjacent hubs Theorem 5.1(3) |
| `SingleHubResidualGap42NoFarC6` | Claim S with a far hub, orders 41–42, assuming no far `C₆` at order 42 | `single-hub/PROOF.md`: the no-far-`C₆` charts at orders 41 and 42 |
| `TwoDegreeFourResidualGap42` | Claim T with nonadjacent hubs, order 42 | `two-degree-four/N42-N44-PROOF.md`: 1,253 search rows |
| `MixedHubResidualGap` | Claim M, orders 41, 43 and 45 | `mixed-hubs/PROOF.md`, `N43-PROOF.md`, `N41-ENUMERATION.md` |

At order 42 the dossier's split of the far-root cases is now complete on one side: a far root
either has a vertex of layer three with two parents, which is refuted in Lean, or lies on no `C₆`.
Closing the headline still needs the four external restrictions and these three residual
propositions; no claim of an unconditional S/T/M theorem is made.

## V.2 What is new in Lean

All paths below are under `lean/MathProofs/ErdosGyarfas/DiameterFour/`.

| Module | Content |
|---|---|
| `SingleHubCore.lean` (new) | `Core`: the single-hub hypotheses without the order; the deficit count at a far root (`far_identity`), its consequences at any order at least 41 (`far_tight₄₁`), parity, the degree bound and chart refutation. `SingleHubFar.Hyp` keeps its definition and forwards through `Hyp.toCore`. |
| `MergedTree.lean` (new) | The labelled radius-three tree in which label `10` has the two parents `4` and `6` (`mtree`, `IsMTree`); its existence `exists_mtree` with injectivity proved layer by layer; the covers of layers one to three; the rim children `rim_ten`, `rim_two`. |
| `SingleHubHex42/Labelling.lean` (new) | The chart `E` (`mtree` and 21 rim slots, labels `21, …, 41`) and `exists_labels`. |
| `SingleHubHex42/Charts.lean` and `SingleHubHex42/Chart/` (new, 46 generated modules) | The chart data and the 168 certificates. |
| `SingleHubHex42.lean` (new) | **`false_of_42`**, `surplus_of_c6` (a `C₆` through a root with no edge inside layers one and two has its opposite vertex in layer three with two parents there), `hasCycleOfLengthThrough_six_of_surplus` (the converse), `hub_degree_mem`. |
| `Basic.lean` | `HasCycleOfLengthThrough`, the `C₆` constructors, `walk_cons_one`, `walk_length_one`. |
| `Completion.lean` | `mentions`, `check_ex_congr`, `check_hub_degree`: a certificate that never mentions the hub's label checks the same at every degree of the hub. |
| `Statements.lean` | Adds `SingleHubResidualGap42NoFarC6`; the 18 earlier definitions are unchanged. |
| `Residual.lean` | `no_far_c6_of_42` and the three bridges of §V.1. |

The argument of `false_of_42`: the deficit count at a far root `x` is `46 - 42 = 4`; a second parent
in layer three costs four, so no edge lies inside layers one to three and layer two has unique
parents. The tree of `x` is then the merged tree, the rim has 21 vertices, and the hub, at distance
four from `x`, carries a rim label with an odd degree among `5, 7, …, 19`.

## V.3 Statement fidelity

A script extracted each proposition of `Statements.lean` at the tranche's start (`3847f7bc7`) and
at the final Lean commit: all 18 comparisons `same=True`; one proposition added, none changed.

The new proposition, verbatim:

```text
def MathProofs.ErdosGyarfas.DiameterFour.SingleHubResidualGap42NoFarC6.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h : V),
  DiamLE G 4 →
    3 < G.degree h →
      (∀ (v : V), v ≠ h → G.degree v = 3) →
        (∃ x, G.dist h x = 4) →
          (Fintype.card V = 42 → ∀ (x : V), G.dist h x = 4 → ¬HasCycleOfLengthThrough G x 6) →
            41 ≤ Fintype.card V → Fintype.card V ≤ 42 → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8
```

The main theorem ends ``… → 1 ≤ surplus G x 3 → False`` under the hypotheses of S at order 42;
the audit's three examples type-check with exactly the bridge types of §V.1. The transcription of
Theorem 5.1 was not changed.

## V.4 Certificates and reproduction

The generator is `research/eg-diameter-four-hubs/lean-certificate/certgen.cpp`, sha256
`bf365d43f745231379220dd01bc9197c38b379b1e85b2ebd0827cf0365f60c0c`. It gains the chart `S42` and,
behind `SHARE_DEGREES`, an emission that defines and kernel-checks once every certificate shared
by the degrees of a hub, using `Completion.check_hub_degree`. Without that variable the output is
unchanged.

```sh
g++ -O2 -std=c++17 -Wall -Wextra certgen.cpp -o certgen
mkdir -p out && SHARE_DEGREES=1 ./certgen S42 out 24 4000 32
```

Run by this lane on the committed generator: the compile exits 0 with no warnings; the run exits 0
in 82 s (`chart S42: n 42, 42 edges, 21 closed, 168 rows, 0 unsafe pairs, 81 clauses`;
`total nodes 3231268, files 45`); 115 of the 168 rows share a certificate with another degree;
and a recursive `diff` of the output against the 46 committed modules reports 0 differences. The
same run without `SHARE_DEGREES` gives 107 files and 1,219 kernel checks instead of 579.

The earlier lane's regeneration log reports all 335 generated modules of the 65 charts byte-identical
(`ALL_CERTIFICATES_BYTE_IDENTICAL charts=65 modules=335`); this lane did not repeat the 63 older
charts.

## V.5 Fresh build (pinned toolchain, empty build directory)

The tree is a `git archive` export of `lean/` at `3382d45b9`, in `/tmp/math140-final-3382d45b9/fresh/lean`.
This lane extracted the same commit and compared: all 708 tracked files are identical (0
differences). The toolchain is `leanprover/lean4:v4.35.0`. The other lane's script
`fresh_seq_build.sh` ran `lake build +M` for each module of its dependency order and then
`lake build`:

```sh
cd /tmp/math140-final-3382d45b9/fresh/lean
while read -r m; do lake build "+$m" || exit 1; done < ../main-deps-order.txt
lake build
```

The log starts `build dir present: none` at 2026-12-11T16:13:12Z. The list has 600 modules, 376 of
them diameter-four modules. **All 602 invocations exited 0** (end 17:00:53Z; summed wall time
2,855.31 s; peak resident set 12,125,584 KB):

```text
ALL_EXIT=0 INVOCATIONS=602 end 2026-12-11T17:00:53Z
Build completed successfully (19278 jobs).
```

## V.6 Warnings as errors

The other lane's `warnings.log` elaborates every diameter-four file with
`lake env lean -DwarningAsError=true` and ends `ALL_WARNINGS_AS_ERRORS_EXIT=0 FILES=376`. This lane
repeated it in the export for `SingleHubHex42.lean`, the one Lean file changed after that run:
exit 0, no output.

## V.7 Forbidden-token scan

On the 376 files of the committed tree, the two scans of Part IV:

```sh
grep -nwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial|elab|syntax|run_cmd|initialize|debug" <files>
grep -nE "sorryAx|ofReduceBool|skipKernelTC|set_option|Lean\.Elab|Lean\.Meta|@\[" <files>
```

Both are empty. There are 4,241 `decide +kernel` evaluations in the tree.

## V.8 `#print axioms` and the constant sweep

This lane's `AxiomAudit5.lean` imports the umbrella and checks the three bridges by examples; it
exits 0. Nine theorems are printed, each `depends on axioms: [propext, Classical.choice,
Quot.sound]`: `SingleHubHex42.false_of_42`, `surplus_of_c6`,
`hasCycleOfLengthThrough_six_of_surplus`, `Chart.refuted`, `no_far_c6_of_42`,
`singleHubResidualGap_of_no_far_c6`, `singleHubTheorem_of_no_far_c6`,
`singleHubTheorem_of_small_no_far_c6` and `Completion.check_hub_degree`. No `sorryAx`.

The other lane's `AxiomSweep.lean` walks every constant of the 376 modules with
`Lean.collectAxioms`; its log ends:

```text
total constants swept: 16479; axiom union = [Quot.sound, Classical.choice, propext]; non-standard = 0
```

## V.9 `leanchecker` replay

The other lane's `CheckAll.lean` imports the toolchain's `LeanChecker` and calls `replayFromImports`
on exactly the 376 named modules, sequentially. This lane ran it in the export:

```sh
cd /tmp/math140-final-3382d45b9/fresh/lean
timeout 1800 lake env lean ../CheckAll.lean
```

It exits 0, with `WALL=967.60 RSS_KB=2813760`; all 376 lines read `replayed …: ok`, from `Basic`
through `SingleHubHex42`, `Residual` and `DiameterFour`. `CheckMissing5.lean`, which names
`MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist`, exits 1 as intended.

## V.10 Commands

| Step | Command | Exit |
|---|---|---:|
| Worktree builds | `lake build …SingleHubTree`, `…MergedTree`, `…SingleHubHex42.Labelling`, `…SingleHubHex42.Chart.All` (90 s), `…SingleHubHex42`, `…Residual` | 0 |
| Generator build and regeneration | the two commands of §V.4, then recursive `diff` | 0; 0 differences in 46 modules |
| Statement fidelity | script comparing `Statements.lean` at `3847f7bc7` and `3382d45b9` | 0; 18 same, 1 added |
| Fresh export and hash check | `git archive HEAD lean`, 708 file comparisons | 0 differences |
| Fresh sequential build | `fresh_seq_build.sh` (other lane) | 0 for all 602 invocations |
| Warnings as errors | the other lane's 376-file run; this lane's run on the last changed file | 0 |
| Forbidden tokens | the two scans of §V.7 | no matches |
| Axiom audit | `lake env lean AxiomAudit5.lean` | 0 |
| Exact kernel replay | the command of §V.9 | 0 for all 376 modules |
| Replay negative control | `lake env lean CheckMissing5.lean` | 1, as intended |
| Paper | the command of §V.12, twice into fresh directories | 0; PDFs identical to the committed file |

## V.11 CI

The workflow is "Lean Action CI", as in §13.

| Head | Event | Run | Result | Created → updated (UTC) |
|---|---|---|---|---|
| `3847f7bc7` | push | 48778025911 | success | 2026-12-11 11:58:39 → 12:32:19 |
| `3847f7bc7` | pull_request | 48778033374 | success | 2026-12-11 11:58:42 → 12:42:56 |
| `6cf296ae9` | push | 48790344899 | success | 2026-12-11 13:16:12 → 13:35:06 |
| `6cf296ae9` | pull_request | 48790356820 | success | 2026-12-11 13:16:16 → 13:37:02 |
| `c1083db69` | push | 48821256924 | success | 2026-12-11 16:06:58 → 17:12:54 |
| `c1083db69` | pull_request | 48821266219 | success | 2026-12-11 16:07:01 → 17:14:29 |

The final Lean commit `3382d45b9` changes one line of `SingleHubHex42.lean` after `c1083db69`; its
first CI is the receipt commit's, reported with the lane's final status.

## V.12 Paper

The preprint keeps its folder, title and three files. It adds a section "A far six-cycle at order
42" and states the absence of a far `C₆` at order 42 as proved in Lean with 168 kernel-checked
rows, in its status table, residual definition and final gap: S needs orders 41 and 42 with no far
`C₆` at order 42. The status table still says that S, T and M are stated exactly in Lean and not
proved there. The edits are the other lane's (`5b3a09e8a`, `7614313cb`); this lane read the claims
that mention order 42 in the source and in the PDF text.

The PDF was rebuilt offline with Tectonic 0.17.0:

```sh
cd preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026
SOURCE_DATE_EPOCH=1796860800 <tectonic> --only-cached --untrusted --keep-logs --outdir <dir> paper.tex
```

Two builds into fresh directories exited 0 and gave PDFs byte-identical to the committed file. The
log has no overfull or underfull box and no undefined reference or citation. The file has **22
pages**, made by `xdvipdfmx`, sha256 **`cef67523c6c9c01cac11f83b6da861e973505112245ae5b8da7197288e061549`**.
All 20 fonts are embedded Latin Modern Type 1C subsets. This lane did not inspect the rendered
pages; the other lane rendered them before it stopped.

## V.13 Files and remaining observations

Against the tranche's start the branch adds 41 hand-written modules and 46 generated ones under
`DiameterFour`, and changes `Basic`, `Completion`, `SingleHubFar`, `SingleHubTree`, `Statements`,
`Residual` and the umbrella. The order-42 chart is 28 MB of generated Lean, close to the order-43
charts (30 MB); sharing certificates between degrees saved 61 files.

- `certgen` crashes if its output directory does not exist: it passes a null stream to `fprintf`.
  Create the directory first, as the README does.
- The remaining mathematical gaps are strictly smaller than at the start: S needs orders 41 and
  42 with no far `C₆` at order 42, rather than orders 41–43. T and M are unchanged. The four
  Theorem-5.1 restrictions are untouched. No attempt is made to hide those gaps behind the new
  certificates or to treat the dossier's remaining C++ searches as Lean proofs.

# Part VI: sixth formalization tranche (math-formalize5-140)

**Verdict: PARTIAL (headline).** S, T and M are still not Lean theorems, and no residual
proposition was discharged. This tranche proves in Lean the dossier's written bound on rim folds
at the orders that remain: with no `C₄` and no `C₈`, at order `42` every far root has an edge
inside its layer three and at most two vertices of layer four with two parents
(`Residual.horiz_three_of_42`). The proof is the three-folds argument of `single-hub/PROOF.md`,
formalized without certificates. It removes one of the three order-42 profiles of S, so S's
residual proposition is restated with one more explicit hypothesis:
`SingleHubResidualGap42Horiz` implies `SingleHubResidualGap42NoFarC6`.

Nothing else moved. T at order 42 and M at orders 41, 43 and 45 were not attempted: each needs a
new case analysis and labelling of the size of `TwoDegreeFour44`. The order-41 case of a far root
on a `C₆` was measured and found out of reach of the certificate search (§VI.4). The four
restrictions of Ducoffe–Dumitru Theorem 5.1 remain unproved inputs; they are an external
computation and were not transcribed.

| Bar item | Result |
|---|---|
| Headline S/T/M unconditional | **Not met.** They are proved from the four restrictions of Theorem 5.1 and the three residual propositions (§VI.1). |
| Headline and prior hypotheses not weakened | **Met.** All 19 propositions of the tranche's start are byte-identical (§VI.3). |
| Largest proved increment | `Residual.horiz_three_of_42`: at order 42 a far root has an edge inside its layer three and at most two folds (`SingleHubRim`). |
| Gap restated as a strictly smaller explicit hypothesis | **Met.** `SingleHubResidualGap42Horiz`, verbatim in §VI.3. |
| Fresh build, pinned toolchain, empty build directory | **Met.** 601 modules including `Main`, then `Main`, then the default target: all 603 invocations exit 0 from an empty build directory (§VI.5). |
| No `sorry`, `admit` or `native_decide` | None in the 377 diameter-four files (§VI.7). |
| `#print axioms` | Only `propext`, `Classical.choice` and `Quot.sound`: for the eight new theorems, and in the sweep over all 16,604 constants of the 377 modules (§VI.8). |
| `leanchecker` replay | All 377 modules pass sequential `replayFromImports`; the negative control fails as intended (§VI.9). |
| CI | Green on the final Lean commit `4de8f842e`, push and pull_request, a full build (§VI.11). |
| Paper PDF | `paper.pdf`: 23 pages, sha256 `f5fbbf80…17c5` (§VI.12). |

**Run details**
- Lane: math-formalize5-140, on nibbles, sole writer, 2026-12-11 and 12. Start: PR head
  `be443b3c3`, worktree clean.
- Target 1: `origin/master` stayed at `07cd3e281`, the merge base, so no merge was needed; checked
  again by `git ls-remote` before this receipt.
- Lean commit: **`4de8f842e7b7598022bdc304fe1e4095959a214f`**, "WIP: at order 42 a far root has at most
  two folds and an edge in layer three". It changes four Lean files and adds no certificate. The
  receipt commit follows it with this file, the documentation, the preprint and a feasibility
  probe in the generator; it changes no Lean file.
- All checks of §§VI.5–VI.9 were run by this lane, in its own export and scratch directory.
- Free disk stayed above 425 GB. The PR remains draft and was not merged.

## VI.1 The exact remaining gap

Lean proves, in `Residual.lean`:
- `horiz_three_of_42`: at order 42, with no `C₄` and no `C₈`, a far root `x` has
  `2 ≤ horiz G x 3` and `surplus G x 4 ≤ 2`;
- `singleHubResidualGap_no_far_c6_of_horiz : SingleHubResidualGap42Horiz → SingleHubResidualGap42NoFarC6`;
- `singleHubTheorem_of_small_horiz` and `singleHubTheorem_of_horiz`.

The bridges of Parts III to V are unchanged. The unproved inputs are now:

| Unproved input | Content | Settled outside Lean by |
|---|---|---|
| `SingleHubSmall`, `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent`, `MixedHubSmall` | The four restrictions of Theorem 5.1 used by the reductions | Theorem 5.1(1), and for adjacent hubs Theorem 5.1(3) |
| `SingleHubResidualGap42Horiz` | Claim S with a far hub, orders 41–42, assuming no far `C₆` at order 42 and an edge inside layer three of every far root at order 42 | `single-hub/PROOF.md`: at 42, one edge with two folds, or two edges; at 41, a far root on a `C₆`, or two edges with one fold |
| `TwoDegreeFourResidualGap42` | Claim T with nonadjacent hubs, order 42 | `two-degree-four/N42-N44-PROOF.md`: 1,253 search rows |
| `MixedHubResidualGap` | Claim M, orders 41, 43 and 45 | `mixed-hubs/PROOF.md`, `N43-PROOF.md`, `N41-ENUMERATION.md` |

Both extra hypotheses of `SingleHubResidualGap42Horiz` are theorems at order 42 under no `C₄` and
no `C₈`; they record which cases are closed. The order-42 case without a far `C₆` now leaves two
profiles. At order 41 the profiles with three or more folds are excluded by the dossier but not in
Lean: that argument needs every far root on no `C₆`, which is known only at order 42.

## VI.2 What is new in Lean

All paths below are under `lean/MathProofs/ErdosGyarfas/DiameterFour/`.

| Module | Lines | Content |
|---|---:|---|
| `SingleHubRim.lean` (new) | 328 | `FarTight`: every far root has no edge inside layers one and two and unique parents in layers two and three. `farTight_of_no_far_c6`: this holds at any order from 41 on which no far vertex lies on a `C₆`. The fold argument of `SingleHubTree`, `SingleHub44` and `SingleHub43` from `SingleHubCore.Core` and `FarTight`: `fold_labels_of_tight`, `false_of_shared_fold`, `false_of_disjoint_folds`, `nbrAt_le_two_of_fold`, `fold_parents`, `false_of_cross_folds`, `false_of_three_folds`, `surplus_four_le_two_of_tight`. Then `surplus_four_le_two` and `two_le_horiz_of_42`. |
| `Statements.lean` | +14 | Adds `SingleHubResidualGap42Horiz` and an import of `Deficit` for `horiz`; the 19 earlier definitions are unchanged. |
| `Residual.lean` | +36 | `horiz_three_of_42` and the three bridges of §VI.1. |
| `DiameterFour.lean` | +3 | Overview entry for `SingleHubRim`. |

The three-folds argument was already formalized for order 43 (`SingleHub43.false_of_three_folds`),
but from `SingleHubFar.Hyp`, which fixes the order at 43 or more. The proofs use only: no `C₄`,
no `C₈`, connectivity, and at each far root that appears the four facts of `FarTight`. `SingleHubRim`
reproduces them with exactly those hypotheses. At order 42 a far root on a `C₆` would have a
second parent in layer three (`SingleHubHex42.surplus_of_c6`), which `Residual.no_far_c6_of_42`
rules out; so every far root is tight, has at most two folds, and the count
`horiz₃ + b₄ = 4` leaves `horiz₃ ≥ 2`.

## VI.3 Statement fidelity

A script extracted each proposition of `Statements.lean` at `be443b3c3` and at `4de8f842e`: all
19 comparisons `same=True`; one proposition added, none changed.

The new proposition, verbatim:

```text
def MathProofs.ErdosGyarfas.DiameterFour.SingleHubResidualGap42Horiz.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h : V),
  DiamLE G 4 →
    3 < G.degree h →
      (∀ (v : V), v ≠ h → G.degree v = 3) →
        (∃ x, G.dist h x = 4) →
          (Fintype.card V = 42 → ∀ (x : V), G.dist h x = 4 → ¬HasCycleOfLengthThrough G x 6) →
            (Fintype.card V = 42 → ∀ (x : V), G.dist h x = 4 → 2 ≤ horiz G x 3) →
              41 ≤ Fintype.card V → Fintype.card V ≤ 42 → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8
```

The audit's three examples type-check with exactly the bridge types of §VI.1. No earlier
proposition or bridge was weakened, and no certificate was added.

## VI.4 Certificates, and the feasibility probe

No chart or certificate changed: the tree still has 4,241 `decide +kernel` evaluations in 335
generated modules, and all 65 charts are those of Part V.

The generator `research/eg-diameter-four-hubs/lean-certificate/certgen.cpp`, sha256
`b041687e58bc5ebc2b63cceb8a29e5e58f86d2f8543cb2b26aef09fbe21f8419`, gains one chart constructor, `S41-u-v`: the merged tree with one rim fold below the
ordinary labels `u < v`, which is the chart of the order-41 case of a far root on a `C₆`. It
compiles with `g++ -O2 -std=c++17 -Wall -Wextra` (exit 0, no warnings). No Lean module uses it.
It was run on single rows (`ONLY=hub,degree`) to measure that case:

```sh
mkdir -p out && ONLY=21,4 ./certgen S41-17-19 out 24 4000 32
```

| Fold below | Hub label, degree | Nodes in the certificate |
|---|---|---|
| `11, 12` (a branch incident to the merged vertex) | `21, 4`; `24, 6`; `30, 10` | 1,625 each, no pieces |
| `11, 12` | `36, 14`; `40, 20` | 373; 5 |
| `17, 19` (the third branch) | `21, 4` | 615,236, in 239 pieces |
| `17, 19` | `28, 6` | 455,748, in 139 pieces |
| `17, 19` | `40, 20` | 7 |

Every run exits 0: all rows are refuted. With the fold in the third branch a certificate is two
orders of magnitude larger than the largest of Part V (35,753 nodes). The dossier's 360 rows of
that case would be hundreds of megabytes of Lean, so it was not formalized; it needs a different
search or a symmetry argument first. The generator's README records the probe.

## VI.5 Fresh build (pinned toolchain, empty build directory)

The tree is this lane's own `git archive` export of `lean/` at `4de8f842e`, in
`/tmp/fh-math-run-0wsq64xo/math140-verify5/final/lean`: all 709 tracked files are those of the
commit. The dependency packages were copied in at the revisions pinned in `lake-manifest.json`
and used as prebuilt; Mathlib was not rebuilt (`56a005855ea1`, the revision of `lakefile.lean`).
`.lake/build` was absent at the start. The toolchain is `leanprover/lean4:v4.35.0`.

```sh
cd /tmp/fh-math-run-0wsq64xo/math140-verify5/final/lean
while read -r m; do lake build "+$m" || exit 1; done < ../final-order.txt
lake build +Main
lake build
```

The order is Part V's list with `SingleHubRim` inserted before `Residual`: 601 modules including
`Main`, 377 of them diameter-four modules. **All 603 invocations exited 0** (2026-12-11T21:41:46Z →
22:29:08Z; summed wall time 2,836.42 s). The peak resident set was 12,166,268 KB:

```text
start 2026-12-11T21:41:46Z; head 4de8f842e; build dir present: none
ALL_EXIT=0 INVOCATIONS=603 end 2026-12-11T22:29:08Z
Build completed successfully (19280 jobs).
```

A first launch of this build was wrong and was discarded: the copy of the packages had failed
silently, so lake began fetching dependencies from the network. It was killed within a minute, the
tree was deleted, and the build above was started from a new export. No other build was running.

## VI.6 Warnings as errors

In the export, the four Lean files changed by `4de8f842e` were elaborated with
`lake env lean -DwarningAsError=true`: `SingleHubRim.lean`, `Residual.lean`, `Statements.lean` and
`DiameterFour.lean`. **All four exited 0**, with no output. The other 373 diameter-four files are
byte-identical to those that passed the 376-file run recorded in Part V.

## VI.7 Forbidden-token scan

On the 377 files of the committed tree, the two scans of Part IV:

```sh
grep -nwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial|elab|syntax|run_cmd|initialize|debug" <files>
grep -nE "sorryAx|ofReduceBool|skipKernelTC|set_option|Lean\.Elab|Lean\.Meta|@\[" <files>
```

Both are empty.

## VI.8 `#print axioms` and the constant sweep

`AxiomAudit6.lean` imports the umbrella and checks the three bridges by examples; it exits 0.
Eight theorems are printed, each `depends on axioms: [propext, Classical.choice, Quot.sound]`:
`horiz_three_of_42`, `SingleHubRim.surplus_four_le_two`, `SingleHubRim.two_le_horiz_of_42`,
`SingleHubRim.false_of_three_folds`, `SingleHubRim.farTight_of_no_far_c6`,
`singleHubResidualGap_no_far_c6_of_horiz`, `singleHubTheorem_of_small_horiz` and
`singleHubTheorem_of_horiz`. No `sorryAx`.

The sweep walks every constant of the 377 modules with `Lean.collectAxioms`; it exits 0 and ends:

```text
total constants swept: 16604; axiom union = [Quot.sound, Classical.choice, propext]; non-standard = 0
```

Each of the 377 module lines reports `non-standard = 0`; `SingleHubRim` has 119 constants, all
theorems but one definition, none unsafe or partial.

**Correction to Part V.** The sweep file used there, which this one extends, contained the line
`#print axioms Residual.no_far_c6_of_42`: a constant that does not exist under that name (it is
`no_far_c6_of_42`, in the parent namespace). So that sweep process exited 1 after printing its
totals. Part V quotes its last line correctly but does not say that the process failed. With the
name corrected the same sweep exits 0.

## VI.9 `leanchecker` replay

`CheckAll6.lean` imports the toolchain's `LeanChecker` and calls `replayFromImports` on exactly
the 377 named modules, sequentially. Run in the export:

```sh
timeout 1800 lake env lean ../CheckAll6.lean
```

It exits 0, with `WALL=977.56 RSS_KB=2806620`. All 377 lines read `replayed …: ok`, from `Basic`
through `SingleHubRim`, `Residual` and `DiameterFour`. `CheckMissing6.lean`, which names
`MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist`, exits 1 as intended.

## VI.10 Commands

| Step | Command | Exit |
|---|---|---:|
| Worktree builds | `lake build …SingleHubRim`, `…Residual`, `…DiameterFour` | 0 |
| Generator build | `g++ -O2 -std=c++17 -Wall -Wextra certgen.cpp` | 0, no warnings |
| Feasibility probe | the eight `certgen S41-…` runs of §VI.4 | 0 each |
| Statement fidelity | script comparing `Statements.lean` at `be443b3c3` and `4de8f842e` | 0; 19 same, 1 added |
| Fresh export and build | `git archive 4de8f842e lean`, then `final_seq_build.sh` | 0 for all 603 invocations |
| Warnings as errors | `lake env lean -DwarningAsError=true` on the four changed files | 0 |
| Forbidden tokens | the two scans of §VI.7 | no matches |
| Axiom audit and sweep | `lake env lean AxiomAudit6.lean`, `lake env lean AxiomSweep6.lean` | 0, 0 |
| Exact kernel replay | the command of §VI.9 | 0 for all 377 modules |
| Replay negative control | `lake env lean CheckMissing6.lean` | 1, as intended |
| Paper | the command of §VI.12, twice into fresh directories | 0; PDFs byte-identical |

## VI.11 CI

The workflow is "Lean Action CI", as in §13.

| Head | Event | Run | Result | Created → updated (UTC) |
|---|---|---|---|---|
| `be443b3c3` | push | 48845727800 | success | 2026-12-11 18:17:56 → 18:20:26 |
| `be443b3c3` | pull_request | 48845738390 | success | 2026-12-11 18:18:00 → 18:20:31 |
| `4de8f842e` | push | 48881328447 | success | 2026-12-11 21:39:02 → 22:30:54 |
| `4de8f842e` | pull_request | 48881337109 | success | 2026-12-11 21:39:05 → 22:22:50 |

The runs on `be443b3c3` are the receipt commit of Part V; they took under three minutes because a
build cache was restored. The runs on `4de8f842e` built the tree in full, for 52 and 44 minutes.
The receipt commit's CI is reported with the lane's final status.

## VI.12 Paper

The preprint keeps its folder, title and three files. It adds Section 12, "Rim folds at a far
root": the three order-42 profiles, the three-folds argument, a proposition stating
`Residual.horiz_three_of_42`, and the restated residual. The status table has a new row; its two
rows on the residual cases, the residual definition, the list of implications (item 8 and its
proof) and the final sentence now name `SingleHubResidualGap42Horiz`. The status table still says
that S, T and M are stated exactly in Lean and not proved there.

The PDF was rebuilt offline with Tectonic 0.17.0:

```sh
cd preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026
SOURCE_DATE_EPOCH=1796860800 <tectonic> --only-cached --untrusted --keep-logs --outdir <dir> paper.tex
```

Two builds into fresh directories exited 0 and gave byte-identical PDFs. The log has no overfull
or underfull box and no undefined reference or citation. The file has **23 pages**, made by
`xdvipdfmx`, sha256 **`f5fbbf8025063284e4905bb6e5baf1b6251f2a5840d69140b668294e6c3817c5`**. All 20
fonts are embedded Latin Modern Type 1C subsets. This lane read the new section and the status
table as extracted text and did not inspect the rendered pages.

`CONTENTS.md`, `lean/docs/erdos-gyarfas-diameter-four-hubs.md`, the preprint README and the
generator README say the same.

## VI.13 Files and remaining observations

The Lean commit adds one module of 328 lines and changes three files, for 383 insertions and one
deletion. Two unfinished drafts reached the working tree during this tranche and the last one,
each with a `sorry`; both were corrected within minutes, before any build or commit, and the
committed history contains none.

- The smallest open case in S, a far root on a `C₆` at order 41, is blocked by certificate size
  for one of its two chart types (§VI.4), not by mathematics.
- The other open cases of S are large enumerations: two edges at order 42 run to hundreds of
  labelled charts without a symmetry argument in Lean.
- No attempt is made to hide the remaining gaps behind the new proposition or to treat the
  dossier's C++ searches as Lean proofs.


---

# Part VII: seventh formalization tranche (math-formalize6-140 & math-formalize6r-140)

**Verdict: PARTIAL (headline).** S, T and M are still not unconditional Lean theorems because all three still depend on Ducoffe–Dumitru Theorem 5.1 (1)/(3) through its four profile restrictions, Claim M retains orders 41 and 43 (`MixedHubResidualGap43`), and `paper.pdf` requires Tectonic regeneration on a TeX-equipped machine (`paper.tex` is updated; no TeX/Tectonic is installed on `dominic`).

However, **every finite-order gap case of Claim S (`SingleHubGap`, orders 41–46) and Claim T (`TwoDegreeFourGap`, nonadjacent hubs, orders 42, 44, 46, 48) is now proved unconditionally in Lean**, and **order 45 of Claim M (`MixedHub45.false_of_45`) is also proved in Lean**, reducing M's residual proposition to `MixedHubResidualGap43` (orders 41 and 43 only).

Tranche 6 proceeded in two halves on the PR branch `peter/eg-diameter-four-hubs-20261129`:
1. **First half (`435128318` → `274d17a59`, GLM lane, 2026-12-12):** Discharged order 42 of Claim S completely (`SingleHub42F` + `SingleHub42H` → `SingleHub42.false_of_42`, `card_le_41_of_single_hub`, `SingleHubResidualGap41`), rebuilt `paper.pdf` (24 pp, sha256 `a21a8b3b…`), and hit its weekly cap before writing Part VII.
2. **Resume half (`274d17a59` → `6dcdcab3a`, `math-formalize6r-140` on `dominic`, 2026-12-13):**
   - Discharged order 41 of Claim S completely via universal hub-free certificates (`SingleHubHex41` + `SingleHub41H` → `SingleHub41.false_of_41`, `card_le_40_of_single_hub`, `singleHub_four_or_eight_of_gt_40`, `singleHubResidualGap41`, `singleHubResidualGap`, `singleHubGap`, `singleHubTheorem_of_singleHubSmall`, `singleHubTheorem_of_dd`), eliminating **all** residual gap in S (`04de9c465`).
   - Built shared parameterized full-tree and merged-tree chart engines (`TreeChart`, `MergedChart`) and discharged order 42 of Claim T completely (`TwoDegreeFour42.false_of_42`, `card_le_40_of_two_degree_four`, `twoDegreeFour_four_or_eight_of_gt_40`, `twoDegreeFourResidualGap42`, `twoDegreeFourResidualGap`, `twoDegreeFourGap`, `twoDegreeFourTheorem_of_small_adj`, `twoDegreeFourTheorem_of_dd`), eliminating **all** residual gap in T (`f22d6de96`).
   - Discharged order 45 of Claim M completely (`MixedHub45.false_of_45`, `card_le_43_of_mixed`, `MixedHubResidualGap43`, `mixedHubResidualGap_of_43`, `mixedHubTheorem_of_small_residual43`, `mixedHubTheorem_of_residual43`), reducing M's residual to orders 41 and 43 (`af7fb6aba`).
   - Updated module docstrings, `lean/docs/erdos-gyarfas-diameter-four-hubs.md`, `research/eg-diameter-four-hubs/lean-certificate/README.md`, `CONTENTS.md`, `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/README.md`, and `paper.tex` (`b9b8785cd`, `6dcdcab3a`).

| Bar item | Result |
|---|---|
| Headline S/T/M unconditional | **Not met.** Claims S and T now have **zero** residual gap (`singleHubGap`, `twoDegreeFourGap`) and depend only on the Theorem 5.1 profile restrictions; Claim M depends on `MixedHubSmall` and `MixedHubResidualGap43` (orders 41 and 43) (§VII.1). |
| Headline and prior hypotheses not weakened | **Met.** All 20 propositions of `Statements.lean` at `435128318` are byte-identical at `6dcdcab3a`; only `SingleHubResidualGap41` and `MixedHubResidualGap43` were added (§VII.3). |
| Largest proved increment | Unconditional proofs of `SingleHubGap` (via `SingleHub42` and `SingleHub41`, order bound `≤ 40`) and `TwoDegreeFourGap` (via `TwoDegreeFour42`, order bound `≤ 40`); `MixedHub45.false_of_45` (order bound `≤ 43`); shared `TreeChart` and `MergedChart` engines (§VII.2). |
| Gap restated strictly smaller | **Met.** S residual: eliminated. T residual: eliminated. M residual: narrowed from `{41, 43, 45}` to `MixedHubResidualGap43` (`{41, 43}`, verbatim in §VII.3). |
| Fresh build, pinned toolchain, empty build directory | **Met.** Fresh `git archive 6dcdcab3a lean` export (996/996 files blob-verified, `.lake/build` absent): `lake build MathProofs.ErdosGyarfas.DiameterFour` (1,941 jobs) exited 0 in 23m10s; CI built full `mathproofs:exe` (19,854 jobs) green (§VII.5, §VII.11). |
| No `sorry`, `admit` or `native_decide` | **Met.** Both forbidden-token scans return 0 matches across all 664 `DiameterFour` files; 9,383 `decide +kernel` evaluations (§VII.7). |
| `#print axioms` | **Met.** Only `propext`, `Classical.choice` and `Quot.sound` on all 30 audited theorems and across all **36,775 constants of all 664 modules** (`non-standard = 0`) (§VII.8). |
| `leanchecker` replay | **Met.** All **664** `DiameterFour` modules pass `LeanChecker.replayFromImports` (0 failures, 4 parallel shards); negative control `CheckMissing7.lean` exits 1 as intended (§VII.9). |
| CI | **Green** on `6dcdcab3a` (`Lean Action CI`, `pull_request` run `49058825949`, `19,854` jobs, `mathproofs:exe` built in 3m55s); also green on `04de9c465` and `274d17a59` (§VII.11). |
| Paper PDF | **Pending TeX rebuild.** `paper.tex` updated (sha256 `a2dfaa49…`, 68 labels, 53 refs, 0 missing); committed `paper.pdf` remains the 24-page Tectonic build from `274d17a59` (sha256 `a21a8b3b98ff240220aa51cb9d4a0c1bae18e94461d22e35f049f716cbbfe382`) because `dominic` has no TeX/Tectonic installed (§VII.12). |

**Run details**
- Lane: `math-formalize6r-140`, on `dominic`, sole worker on PR #140, 2026-12-13 UTC. Worktree `/root/projects/math/math-proofs/worktrees/math-verify-140-agy` on `peter/eg-diameter-four-hubs-20261129`, mirrored to `origin/lane/math-verify-140-wip-20261210`.
- Start: PR head `274d17a5953c72a54754461f4455cef55d90894f` (with tranche-5 head `435128318` behind it). `origin/master` stayed at `07cd3e281292b9e13387a5982d4298a4bdfb8d5c` (0 commits ahead of PR head; re-checked via `git fetch origin master && git rev-list --left-right --count HEAD...origin/master` → `33 0`).
- Lean commits of the resume half:
  - `04de9c465b3ddbf31c6b6622f551754cda421717`: "Discharge single-hub order 41 completely via hub-independent certificates"
  - `f22d6de96f51713d10aca1564b0aa2c1c1f2df5d`: "Discharge two-degree-four order 42 completely via universal certificates"
  - `af7fb6aba6593b771fb95fefdb9d22082d60f7a3`: "Discharge mixed-hub order 45 completely via universal certificates"
  - `b9b8785cdb05f36d4aa124ab9d13168854486d46`: "Update docs, preprint source, CONTENTS.md, and certificate README for S41/T42/M45"
  - `6dcdcab3adf27df61b91c0dbc0d278e93134a2a8`: "Fix exact Lean identifier citations in docs, preprint, and DiameterFour docstring"
- Receipt commit: this commit adding Part VII to `VERIFY-140.md` (changes no Lean file).
- Dossier integrity: `git diff 435128318 6dcdcab3a -- research/eg-diameter-four-hubs ':!research/eg-diameter-four-hubs/lean-certificate'` is empty (`0` diff lines).
- Disk guard: root stayed at 120 GiB free (above 100 GiB floor); workshop volume `/mnt/HC_Volume_107098187` stayed above 539 GiB free; fresh export directory deleted after checks. PR remains draft, unmerged, no PR comment posted.

## VII.1 The exact remaining gap

Lean proves unconditionally in `Residual.lean`:
- `singleHubResidualGap41 : SingleHubResidualGap41`, `singleHubResidualGap : SingleHubResidualGap`, `singleHubGap : SingleHubGap`, `card_le_40_of_single_hub`, `singleHub_four_or_eight_of_gt_40`;
- `singleHubTheorem_of_singleHubSmall : SingleHubSmall → SingleHubTheorem`, `singleHubTheorem_of_dd : DucoffeDumitruOrder40 → SingleHubTheorem`;
- `twoDegreeFourResidualGap42 : TwoDegreeFourResidualGap42`, `twoDegreeFourResidualGap : TwoDegreeFourResidualGap`, `twoDegreeFourGap : TwoDegreeFourGap`, `card_le_40_of_two_degree_four`, `twoDegreeFour_four_or_eight_of_gt_40`;
- `twoDegreeFourTheorem_of_small_adj : TwoDegreeFourSmall → TwoDegreeFourAdjacent → TwoDegreeFourTheorem`, `twoDegreeFourTheorem_of_dd : DucoffeDumitruOrder40 → DucoffeDumitruCubic48 → TwoDegreeFourTheorem`;
- `card_le_43_of_mixed`, `mixedHubResidualGap_of_43 : MixedHubResidualGap43 → MixedHubResidualGap`, `mixedHubTheorem_of_small_residual43`, `mixedHubTheorem_of_residual43`.

The remaining unformalized inputs across all three claims are now strictly:

| Unproved input | Content | Settled outside Lean by |
|---|---|---|
| `SingleHubSmall`, `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent`, `MixedHubSmall` | The four profile restrictions of Ducoffe–Dumitru Theorem 5.1 (1)/(3) | Theorem 5.1(1), and for adjacent hubs in T Theorem 5.1(3) (external SAT-modulo-symmetries computation) |
| `MixedHubResidualGap43` | Claim M at orders `41` and `43` | `mixed-hubs/N43-PROOF.md` (1,760 patches across 5 shards) and `N41-ENUMERATION.md` (26,443 patches, 34,115 rows, 10.85M states), replayed in Part I |

Claims S and T have **no** remaining residual enumeration gap. Order 43 of M (with heterogeneous irregular `a₂ = 1` / `b₃ = 1` charts and short-cycle `C₅`/`C₆` W-neighbour screening across 1,760 patches) and order 41 of M (26,443 patches / 10.85M states) remain open for a future tranche.

## VII.2 What is new in Lean (tranche 6 full delta `435128318..6dcdcab3a`)

All paths are under `lean/MathProofs/ErdosGyarfas/DiameterFour/` (total `DiameterFour` files increased from `377` at Part VI to `664`: `+258` in `SingleHub42`, `+29` in `SingleHub41` / `TreeChart` / `MergedChart` / `TwoDegreeFour42` / `MixedHub45`).

| Module(s) | Content |
|---|---|
| `SingleHub42F*`, `SingleHub42H*`, `SingleHub42` (GLM half, 258 files) | Order 42 in S: `SingleHub42F` (86 charts, 3,648 rows, 293,897 nodes, 172 generated modules) and `SingleHub42H` (29 orbits under 1,024-element rooted-tree automorphism group, 1,400 rows, 71 generated modules) → `SingleHub42.false_of_42`. |
| `Completion.lean` (+57 lines) | Universal hub-free certificate transfer lemmas: `check_ex_of_nil`, `check_one_of_nil`, `check_two_of_nil`, `check_add_second`, `degOf_two_gen`, `degOf_two`. |
| `SingleHubCore.lean` (+19 lines) | Order-41 parity helper for `SingleHub41`. |
| `SingleHubHex41/` + `SingleHubHex41.lean` (8 files, 5 generated) | Order 41 far-`C₆` exclusion (`SingleHubHex41.false_of_41`): 2 fold orbits `(11, 12)` and `(17, 19)`, 5 universal certificates covering all 360 rows in **33,206 nodes** (10 cut pieces). Overcomes Part VI's 615k-node single-row barrier. |
| `SingleHub41H/` + `SingleHub41H.lean` (7 files, 3 generated) | Order 41 no-far-`C₆` exclusion (`SingleHub41H.false_of_two_horiz_fold`): `horiz₃ = 4, b₄ = 1`, normalized to **49** feasible orbits, **5,974 nodes** (0 cut pieces). |
| `SingleHub41.lean` | Combines `SingleHubHex41`, `SingleHubRim`, and `SingleHub41H` → `SingleHub41.false_of_41`. |
| `TreeChart.lean` (837 lines), `MergedChart.lean` (489 lines) | Shared parameterized full-tree and merged-tree chart engines supporting arbitrary layer-three hub excesses, horizontal edges, rim folds, and universal hub-free refutation transfers. |
| `TwoDegreeFour42/` + `TwoDegreeFour42.lean` (12 files, 7 generated) | Order 42 in T (`TwoDegreeFour42.false_of_42`): `Basic`, `CaseT0` (33 charts, 5,153 nodes), `CaseNot0Mixed` (`b₃ = 1`, 5 charts, 2,953 nodes), `CaseNot0Tree` (`t = 1`: 181 orbits, 21,382 nodes; `t = 2`: 75 orbits, 8,975 nodes), `Normalize`, and `Certs*` — **294 orbits/charts, 38,463 nodes** (1 cut piece). |
| `MixedHub45/Certs.lean` + `MixedHub45.lean` (2 files, 1 generated) | Order 45 in M (`MixedHub45.false_of_45`): proves `Hyp.exists_far_two_nbrs` across all 4 `dist h k ∈ {1, 2, 3, 4}` cases, excludes `b₃ = 1`, and refutes `t ∈ {0, 1, 2, 3}` via **6** universal charts (**10,894 nodes**, 2 cut pieces). |
| `Statements.lean` | Adds `SingleHubResidualGap41` and `MixedHubResidualGap43`; all 20 prior propositions unchanged. |
| `Residual.lean` | Adds unconditional `singleHubGap`, `twoDegreeFourGap`, `card_le_40_of_single_hub`, `card_le_40_of_two_degree_four`, `card_le_43_of_mixed`, and all updated headline bridges while preserving every prior theorem verbatim. |

## VII.3 Statement fidelity

A Python script extracted every `def` block of `Statements.lean` at `435128318` (tranche-5 head) and `6dcdcab3a`:
- `old count=20, new count=22`
- `removed=[]`, `changed=[]` (all 20 prior definitions are byte-identical)
- `added=['SingleHubResidualGap41', 'MixedHubResidualGap43']`

The two new propositions, verbatim from `AxiomAudit7.lean`:

```text
def MathProofs.ErdosGyarfas.DiameterFour.SingleHubResidualGap41.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h : V),
  DiamLE G 4 →
    3 < G.degree h →
      (∀ (v : V), v ≠ h → G.degree v = 3) →
        (∃ x, G.dist h x = 4) → Fintype.card V = 41 → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8
def MathProofs.ErdosGyarfas.DiameterFour.MixedHubResidualGap43.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 →
    G.degree h = 4 →
      G.degree k = 5 →
        (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) →
          Fintype.card V = 41 ∨ Fintype.card V = 43 → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8
```

All 16 bridge and unconditional-gap `example`s in `AxiomAudit7.lean` (including all three Part I bridges `singleHubTheorem_of`, `twoDegreeFourTheorem_of`, `mixedHubTheorem_of`) type-check at universe 0. Every Lean identifier newly cited in `paper.tex` was `#check`ed in the fresh export (`PAPER_NAMES_CHECK=OK`).

## VII.4 Certificates and byte-for-byte reproduction

The generator `research/eg-diameter-four-hubs/lean-certificate/certgen.cpp` (sha256 `063c4c15deb0f3137c5013c73aa23330481cf54fa55490203a9ad144bb1c1549`) compiles cleanly with `g++ -O2 -std=c++17 -Wall -Wextra` (exit 0, zero warnings). All four new universal modes were regenerated from scratch into a temporary directory and compared with `diff -u` against all 16 committed generated files (`SingleHubHex41/Certs*.lean`, `SingleHub41H/{Certs00,Certs01,Certificates}.lean`, `TwoDegreeFour42/{Normalize,Certs*}.lean`, `MixedHub45/Certs.lean`):

```text
=== U-S41Hex ===
U-S41Hex 11-12: bulk=58 nodes, p22=189 nodes
U-S41Hex 17-19: bulk=106, p21=14552, p34=18301 nodes
=== U-S41H ===
U-S41H: 49 feasible orbits
U-S41H: total 5974 nodes across 49 orbits (2 files)
=== U-T42 ===
U-T42 m0: 41 nodes
U-T42 1h2f: 11 orbits, 1953 nodes
U-T42 2h0f: 21 orbits, 3159 nodes
U-T42 mixed: 5 charts, 2953 nodes
U-T42 t1: 181 orbits, 21382 nodes
U-T42 t2: 75 orbits, 8975 nodes
U-T42 GRAND TOTAL: 38463 nodes
=== U-M45 ===
U-M45 refuted_t0        : 9777 nodes
U-M45 refuted_t1        : 85 nodes
U-M45 refuted_t2_18_20  : 533 nodes
U-M45 refuted_t2_19_20  : 104 nodes
U-M45 refuted_t3_19     : 200 nodes
U-M45 refuted_t3_20     : 195 nodes
U-M45 total: 10894 nodes
=== DIFF CHECK ===
ALL_UNIVERSAL_DIFFS_ZERO=1
```

Across all of `DiameterFour` there are now **594** generated modules and **9,383** `decide +kernel` evaluations.

## VII.5 Fresh build (pinned toolchain, empty build directory)

A clean export of `lean/` was extracted with `git archive b9b8785cd lean` into `/root/projects/math/scratch/verify-140-cache/fresh-export/lean` (with prebuilt pinned `.lake/packages` hardlinked from the worktree and `.lake/build` completely absent; toolchain `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`):

```sh
/usr/bin/time -v taskset -c 0-7 lake build MathProofs.ErdosGyarfas.DiameterFour
```

```text
start 2026-12-13T02:29:57Z; head b9b8785cd; build dir present: none
✔ [1940/1941] Built MathProofs.ErdosGyarfas.DiameterFour.Residual (2.1s)
✔ [1941/1941] Built MathProofs.ErdosGyarfas.DiameterFour (1.2s)
Build completed successfully (1941 jobs).
Elapsed (wall clock) time: 23:10.49
Maximum resident set size (kbytes): 3733632
Exit status: 0
```

After the one-line docstring citation fix in `6dcdcab3a` (`DiameterFour.lean` and `lean/docs/erdos-gyarfas-diameter-four-hubs.md`), those two files were synced from `6dcdcab3a`, `MathProofs.ErdosGyarfas.DiameterFour` was rebuilt (exit 0), and all **996** tracked files under `lean/` were verified blob-identical to `6dcdcab3adf27df61b91c0dbc0d278e93134a2a8` (`FRESH_EXPORT_BLOB_MATCH=OK files=996`). The full repository default target `mathproofs:exe` (`19,854` jobs) built cleanly in GitHub Actions on `6dcdcab3a` (§VII.11).

## VII.6 Warnings as errors

1. Across the entire fresh build log of all 664 `DiameterFour` modules (`fresh_df_build.log`), excluding Lake's repository-wide Mathlib module-system hint, there were **0** warnings (`ZERO non-module-system warnings across all 664 modules!`).
2. All **37** Lean files added or modified between `274d17a59` and `6dcdcab3a` were individually elaborated in the fresh export with `lake env lean -DwarningAsError=true`: **all 37 exited 0 with no output** (`ALL_WARNINGS_AS_ERRORS_EXIT=0 COUNT=37`, plus re-check on `DiameterFour.lean` at `6dcdcab3a`).

## VII.7 Forbidden-token scan

On all **664** `.lean` files of `DiameterFour` in the fresh export:

```sh
grep -nwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial|elab|syntax|run_cmd|initialize|debug" <664 files>
grep -nE "sorryAx|ofReduceBool|skipKernelTC|set_option|Lean\.Elab|Lean\.Meta|@\[" <664 files>
```

**Both scans returned zero matches** (`xargs grep` exit 123 = no match in any file).

## VII.8 `#print axioms` and the 664-module constant sweep

`AxiomAudit7.lean` was run in the fresh export at `6dcdcab3a` (`lake env lean AxiomAudit7.lean`, exit **0**, `wall=2.60 s maxrss=2124896 KB`):
- Every audited theorem — `radius_three`, `Completion.check_sound`, `Completion.check_ex_of_nil`, `Completion.check_one_of_nil`, `Completion.check_two_of_nil`, `Completion.check_add_second`, `SingleHub42.false_of_42`, `SingleHubHex41.false_of_41`, `SingleHub41H.false_of_two_horiz_fold`, `SingleHub41.false_of_41`, `card_le_40_of_single_hub`, `singleHub_four_or_eight_of_gt_40`, `singleHubResidualGap41`, `singleHubResidualGap`, `singleHubGap`, `singleHubTheorem_of_singleHubSmall`, `singleHubTheorem_of_dd`, `TwoDegreeFour42.false_of_42`, `card_le_40_of_two_degree_four`, `twoDegreeFour_four_or_eight_of_gt_40`, `twoDegreeFourResidualGap42`, `twoDegreeFourResidualGap`, `twoDegreeFourGap`, `twoDegreeFourTheorem_of_small_adj`, `twoDegreeFourTheorem_of_dd`, `MixedHub45.false_of_45`, `card_le_43_of_mixed`, `mixedHubResidualGap_of_43`, `mixedHubTheorem_of_small_residual43`, `mixedHubTheorem_of_residual43` — reports strictly:
  `depends on axioms: [propext, Classical.choice, Quot.sound]`.
- The full constant sweep via `Lean.collectAxioms` across all **664** modules of `DiameterFour` reports:

```text
modules swept: 664; total constants swept: 36775; axioms=0, opaques=0, unsafe=0, partial=2; axiom union = [Quot.sound, Classical.choice, propext]; non-standard = 0
```

The two `partial` entries are Lean's compiler-generated structural recursion helpers `Completion.mentions._unsafe_rec` (Part V) and `SingleHub42F.rimSource._unsafe_rec` (GLM half of tranche 6); there are zero user `partial`, `unsafe`, `opaque`, or `axiom` declarations anywhere in the 664 modules.

## VII.9 `leanchecker` replay

`CheckAll7_shard0.lean` through `CheckAll7_shard3.lean` (166 modules each, partitioning all **664** `DiameterFour` modules) called `LeanChecker.replayFromImports` sequentially within each shard in the fresh export at `6dcdcab3a`:

```text
SHARD 0 OK: replayed=166 (shard0 wall=400.93 s maxrss=2665664 KB)
SHARD 1 OK: replayed=166 (shard1 wall=763.41 s maxrss=2941628 KB)
SHARD 2 OK: replayed=166 (shard2 wall=786.48 s maxrss=2670724 KB)
SHARD 3 OK: replayed=166 (shard3 wall=658.73 s maxrss=3980532 KB)
leanchecker_end 2026-12-13T03:09:06Z elapsed=787s total_replayed=664 fail=0
ALL_664_LEANCHECKER_REPLAY=OK
```

Negative control `CheckMissing7.lean` (`MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist`) exited **1** as intended (`object file ... DoesNotExist.olean ... does not exist`).

## VII.10 Commands

| Step | Command | Exit |
|---|---|---:|
| Generator build & universal regeneration | `g++ -O2 -std=c++17 -Wall -Wextra certgen.cpp`, then `U-S41Hex`, `U-S41H`, `U-T42`, `U-M45` + `diff -u` | 0; 0 diffs across all 16 files |
| Statement fidelity (`435128318` vs `6dcdcab3a`) | Python `def` extractor on `Statements.lean` | 0; 20 same, 2 added, 0 changed |
| Dossier unchanged check | `git diff 435128318 6dcdcab3a -- research/eg-diameter-four-hubs ':!…/lean-certificate'` | 0; 0 diff lines |
| Fresh export & blob verification | `git archive b9b8785cd lean`, synced to `6dcdcab3a`, 996 `git hash-object` checks | 0; 996/996 match |
| Fresh build (empty `.lake/build`) | `taskset -c 0-7 lake build MathProofs.ErdosGyarfas.DiameterFour` | 0 (1,941 jobs, 23m10s) |
| Warnings as errors | `lake env lean -DwarningAsError=true` on all 37 files changed in `274d17a59..6dcdcab3a` | 0; no output |
| Forbidden-token scans | Both `grep` scans of §VII.7 on all 664 `DiameterFour` files | no matches |
| Axiom audit & 664-module sweep | `lake env lean AxiomAudit7.lean` | 0 (36,775 constants, `non-standard = 0`) |
| Paper identifier check | `lake env lean --stdin` `#check` of all 29 newly cited Lean identifiers | 0 (`PAPER_NAMES_CHECK=OK`) |
| Exact kernel replay | `CheckAll7_shard0..3.lean` (`LeanChecker.replayFromImports` on all 664 modules) | 0 (`total_replayed=664`, `fail=0`) |
| Replay negative control | `lake env lean CheckMissing7.lean` | 1, as intended |

## VII.11 CI

The workflow is "Lean Action CI" (`leanprover/lean-action@v1`), building the full repository default target `mathproofs:exe`:

| Head | Event | Run | Result | Created → updated (UTC) |
|---|---|---|---|---|
| `274d17a59` | push | 48951939326 | success | 2026-12-12 08:23:09 → 08:42:28 |
| `274d17a59` | pull_request | 48951943380 | success | 2026-12-12 08:23:12 → 08:36:43 |
| `04de9c465` | push | 49052721465 | success | 2026-12-13 01:45:00 → 03:07:36 |
| `04de9c465` | pull_request | 49052726446 | success | 2026-12-13 01:45:03 → 02:46:12 |
| `6dcdcab3a` | pull_request | 49058825949 | success | 2026-12-13 02:55:14 → 02:59:11 (`19,854` jobs, `mathproofs:exe` built) |

The `push` run on `6dcdcab3a` (`49058821269`) and the receipt commit's CI follow in GitHub Actions.

## VII.12 Paper

`preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.tex` (sha256 `a2dfaa496b7279f6a1ab26be8787af6d5e5da52fc00605ae8ed2edde0d5503a2`) has been updated to match the exact tranche-6 Lean formalization:
- Adds sections for `SingleHub41` (`sec:s41`), `TwoDegreeFour42` (`sec:t42`), and `MixedHub45` (`sec:m45`), extends `Theorem~\ref{thm:residual}` with items (10)–(12), updates the abstract, Table 1 (status table), Table 2 (module map), and Section "What is not proved" to state accurately that `SingleHubGap` and `TwoDegreeFourGap` are proved unconditionally while Claims S, T, M remain conditional on Theorem 5.1 (plus `MixedHubResidualGap43` for M).
- Structural checks on `paper.tex` passed: 68 `\label`s, 53 `\ref`s, 0 missing references, balanced braces, and all 29 newly referenced Lean identifiers verified by Lean (`PAPER_NAMES_CHECK=OK`).
- **PDF status:** `dominic` has no TeX or Tectonic installation (confirmed across `/root`, `/usr`, `/opt`, and `/mnt/HC_Volume_107098187`), and standing rules forbid fresh software installs without owner permission. Therefore `paper.pdf` was **not** regenerated on `dominic`; the committed `paper.pdf` remains the verified 24-page Tectonic 0.17.0 build from `274d17a59` (through `SingleHub42`), sha256 **`a21a8b3b98ff240220aa51cb9d4a0c1bae18e94461d22e35f049f716cbbfe382`**. Both `CONTENTS.md` and the preprint `README.md` mark it clearly as pending Tectonic regeneration (`SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs --outdir <dir> paper.tex`) on a TeX-equipped machine.


---

# Part VIII: eighth formalization tranche (`math-formalize7r-140`) — Claim M order 43 discharged (`MixedHub43`), reduced to `MixedHubResidualGap41`

**Verdict: PARTIAL (headline).** All finite-order gap cases of **Claim S** (`SingleHubGap`, orders 41–46) and **Claim T** (`TwoDegreeFourGap`, nonadjacent hubs, orders 42, 44, 46, 48) remain proved unconditionally, and **Claim M order 43** (`MixedHub43.false_of_43`) is now proved unconditionally in Lean with kernel-checked certificates. Consequently Claim M's unconditional order bound (with no `C₄` and no `C₈`) tightens from `43` to **`41`** (`card_le_41_of_mixed`), and the sole remaining finite-order residual gap across the entire PR shrinks from `MixedHubResidualGap43` (orders 41 and 43) to **`MixedHubResidualGap41` (order 41 only)**! No statement or hypothesis of Parts I–VII was changed or weakened (§VIII.3).

| Bar item | Result |
|---|---|
| Headline S/T/M unconditional | **Not met.** S and T follow from Ducoffe–Dumitru Theorem 5.1 (or its profile restrictions) alone with **zero** residual gap. M follows from Theorem 5.1(1) (or `MixedHubSmall`) together with `MixedHubResidualGap41` (order 41 only, §VIII.1). |
| Headline and prior hypotheses not weakened | **Met.** All 22 prior definitions of `Statements.lean` at `dad61bc26` are byte-identical at `815a80c98` / `eb3bda801`; all 55 prior theorem signatures in `Residual.lean` are byte-identical (§VIII.3). |
| Largest proved increment | **`MixedHub43`** (19 new Lean modules: `Defs`, `Basic`, `CaseT0`, `CaseB3`, `CaseT2`, `CaseT3`, `MixedHub43`, plus 12 generated `Certs*`/`Normalize*` modules — 1,507 orbit/chart certificates, 121,263 nodes total, 1 cut-piece orbit split into 3 sub-pieces). Proves `MixedHub43.false_of_43`, `card_le_41_of_mixed`, `mixedHubResidualGap43_of_41`, `mixedHubResidualGap_of_41`, `mixedHubTheorem_of_small_residual41`, `mixedHubTheorem_of_residual41` (§VIII.2). |
| Fresh build, pinned toolchain, empty build directory | **Met.** `git archive 815a80c98 lean` with absent `.lake/build` (toolchain `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`): `lake build MathProofs.ErdosGyarfas.DiameterFour` built all 1,960 jobs with exit **0** (`22m40s`, 0 non-module-system warnings). 1,015/1,015 tracked `lean/` files verified blob-identical (§VIII.5). |
| Warnings as errors | **Met.** All 22 new/modified Lean files (all 19 `MixedHub43` files + `Statements.lean`, `Residual.lean`, `DiameterFour.lean`) individually passed `lake env lean -DwarningAsError=true` with exit **0** and no output (§VIII.6). |
| No `sorry`, `admit` or `native_decide` | **Met.** Zero matches across all **683** `DiameterFour` files on both forbidden-token scans (`9,527` `decide +kernel` evaluations, §VIII.7). |
| `#print axioms` & constant sweep | **Met.** Only `propext`, `Classical.choice`, and `Quot.sound` across all **683** `DiameterFour` modules (**38,355** constants swept, `axioms=0, opaques=0, unsafe=0, non-standard=0`, §VIII.8). |
| `leanchecker` replay | **Met.** All **683** `DiameterFour` modules replayed via `LeanChecker.replayFromImports` across 4 balanced shards (`elapsed=759s`, `total_replayed=683`, `fail=0`); negative control `DoesNotExist` exited **1** as intended (§VIII.9). |
| Certificate regeneration | **Met.** `certgen.cpp` (sha256 `e2df5c2c…`) compiles cleanly with `g++ -O2 -std=c++17 -Wall -Wextra` (0 warnings) and regenerates all **28** universal modules across all five `U-*` modes (`U-S41Hex`, `U-S41H`, `U-T42`, `U-M45`, `U-M43`) with **0** byte differences (`10.55s` total, §VIII.4). |
| CI | **Green** on `47cc748e4` (`push` run `49066637081`) and `815a80c98` (`pull_request` run `49066881509` building all `19,892` jobs / `mathproofs:exe`, plus `push` run `49066877675`). Master-merge commit `eb3bda801` and this receipt commit follow in GitHub Actions (§VIII.11). |
| Paper (`paper.tex` / `paper.pdf`) | `paper.tex` updated to match Lean exactly (`2f5f1073…`, 71 labels, 57 refs, 0 missing, all 20 newly cited Lean identifiers `#check`ed). `paper.pdf` remains the verified 24-page Tectonic 0.17.0 build from `274d17a59`, sha256 `a21a8b3b98ff240220aa51cb9d4a0c1bae18e94461d22e35f049f716cbbfe382` (no TeX/Tectonic installed on `dominic`; fresh installs prohibited without owner permission, §VIII.12). |

**Run details**
- Lane: `math-formalize7r-140` (Antigravity sole writer on `dominic`, 2026-12-13 UTC), worktree `/root/projects/math/math-proofs/worktrees/math-verify-140-agy` on `peter/eg-diameter-four-hubs-20261129` (mirrored to `lane/math-verify-140-wip-20261210`).
- Start: PR head `dad61bc26409bad7821de9b4dc02062db48db753` (Part VII). `origin/master` moved during the session from `07cd3e281` to `bf871a338c3f8b2258e44b544b5d12184d3520a0` (PR #318 `PosetSharedMiddle`) and was cleanly merged into the PR branch in commit `eb3bda801` (resolving only the adjacent entry in `CONTENTS.md`; `0` diff lines across all `DiameterFour` Lean files).
- Commits on branch since `dad61bc26`:
  - `47cc748e42144b5fc0bb350105f7741804762e01`: "lean(diameter-four): formalize MixedHub43 (Claim M order 43) and reduce to MixedHubResidualGap41"
  - `815a80c98627201e18e22c87f5ff220aa6ebfc00`: "docs(diameter-four): sync paper.tex, READMEs, scope doc, and CONTENTS.md for MixedHub43"
  - `eb3bda80119a6425eac783feeccbe95d67e6d21b`: "Merge origin/master (bf871a338, PR #318) into PR #140 branch"
  - Receipt commit: this commit adding Part VIII to `VERIFY-140.md` (changes no Lean file).
- Dossier integrity: `git diff dad61bc26 815a80c98 -- research/eg-diameter-four-hubs ':!research/eg-diameter-four-hubs/lean-certificate'` is empty (`0` diff lines).
- Disk guard: root stayed at 120 GiB free (above 100 GiB floor); workshop volume `/mnt/HC_Volume_107098187` stayed above 538 GiB free; fresh export directory deleted after all checks. PR remains draft, unmerged, no PR comment posted.

## VIII.1 The exact remaining gap (and assessment of `MixedHub41` & Theorem 5.1)

Lean now proves unconditionally in `Residual.lean`:
- All Part VII unconditional bounds and gaps (`singleHubGap`, `twoDegreeFourGap`, `card_le_40_of_single_hub`, `card_le_40_of_two_degree_four`, `singleHubTheorem_of_dd`, `twoDegreeFourTheorem_of_dd`, etc.);
- Claim M order 43 and tighter order bound: `MixedHub43.false_of_43`, `card_le_41_of_mixed` (`n ≤ 41` with no `C₄` and no `C₈`), `mixedHubResidualGap43_of_41 : MixedHubResidualGap41 → MixedHubResidualGap43`, `mixedHubResidualGap_of_41 : MixedHubResidualGap41 → MixedHubResidualGap`, `mixedHubTheorem_of_small_residual41 : MixedHubSmall → MixedHubResidualGap41 → MixedHubTheorem`, `mixedHubTheorem_of_residual41 : DucoffeDumitruOrder40 → MixedHubResidualGap41 → MixedHubTheorem`.

The remaining unformalized inputs across all three claims are now strictly:

| Unproved input | Content | Settled outside Lean by |
|---|---|---|
| `SingleHubSmall`, `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent`, `MixedHubSmall` | The four profile restrictions of Ducoffe–Dumitru Theorem 5.1 (1)/(3) | Theorem 5.1(1) (`n ≤ 40`, `δ ≥ 3`), and for adjacent hubs in T Theorem 5.1(3) (cubic `n ≤ 48`), external SAT-modulo-symmetries computation (arXiv:2609.28594v1) |
| `MixedHubResidualGap41` | Claim M at order `41` only | `mixed-hubs/N41-ENUMERATION.md` and `n41-final.cpp` (26,443 base patches, 34,115 ordered hub placements, 10,853,633 recursive states across 4 shards), replayed in Part I |

**Why `MixedHubResidualGap41` and the four Theorem 5.1 restrictions stay open in this tranche:**
1. **`MixedHub41` (`n = 41`):** At order 41 the W-root deficit rises to `5 + t ≤ 8`. Unlike order 43 (where `a₂ = 0` follows analytically from `no_t0` and `b₃ ≤ 1`), order 41 allows:
   - `a₂ = 1` (`horiz₂ = 2`, cost 6, leaving `rem = t - 1 ∈ {0, 1, 2}` across 4 non-tree L2-horizontal base topologies requiring new `L2HorizChart` Lean infrastructure);
   - `b₃ = 2` (eliminable analytically only *after* `no_t0` at order 41 is proved, where `t = 0` itself has `rem = 5`);
   - `b₃ = 1` with `rem = 1 + t ≤ 4` and `b₃ = 0, a₂ = 0` with `rem = 5 + t ≤ 8` (up to 4 horizontal edges or 8 folds).
   The dossier's `n41-final.cpp` required **26,443 base patches, 34,115 ordered hub rows, and 10,853,633 recursive search states** (~100× the search size of `MixedHub43`). Emitting explicit kernel-checked refutation trees at that scale is beyond a single Lean tranche without a fundamentally denser certificate format or multi-tranche campaign; `MixedHubResidualGap41` is therefore the sharpest, cleanest single-order stopping boundary.
2. **Ducoffe–Dumitru Theorem 5.1 restrictions (`SingleHubSmall`, `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent`, `MixedHubSmall`):** Each covers `n ≤ 40` (or cubic `n ≤ 48` after deleting the adjacent hub edge in T) and requires finding a dyadic cycle of length `4, 8, 16, 32`. No short analytical proof is known; the literature settles these orders exclusively via Ducoffe–Dumitru's SAT-modulo-symmetries search, which is explicitly an external hypothesis ("External computer verification; never proved here").

## VIII.2 What is new in Lean (`dad61bc26..eb3bda801`, `DiameterFour` delta)

Total `DiameterFour` Lean files increased from `664` at Part VII to **`683`** (`+19` files in `MixedHub43` / `MixedHub43/`):

| Module(s) | Content |
|---|---|
| `MixedHub43/Defs.lean` | Core constants (`mparents`, `mLabelMask`, `mBranchCov`, `mBranchCRim`, `mAut`, `mCBase`, `validMFolds`, `allTreePairs`, `allMTreePairs`, `validFolds`). |
| `MixedHub43/Basic.lean` | `Hyp` structure, ball bound `exists_w_root` (`|B₂(h)| ≤ 15, |B₂(k)| ≤ 17 ⟹ |W| ≥ 11`), `identity`, sorted `horiz_extract_*` / `fold_extract_*` and transfer lemmas, pure graph-theory eliminations `no_a2`, `dist_h_eq_three_of_no_t0_no_t2`, `no_b3_t1` (eliminating the massive `b₃ = 1, t = 1` search analytically), `no_t1_b3_eq_0`, `no_t3_same_branch`, `no_l3_edge_in_w_branch`, `no_fold_in_w_branch`. |
| `MixedHub43/CaseT0.lean`, `CertsT0.lean`, `NormalizeT0.lean` | Step 1 (`Hyp.no_t0`): 12 universal hub-free charts (`3` for `0h + 3f`, `9` for `1h + 1f`), **1,948 nodes** (0 cuts). |
| `MixedHub43/CaseB3.lean`, `CertsB3.lean`, `NormalizeB3.lean` | Step 3 (`Hyp.no_b3_t2`, `Hyp.no_b3_t3`): 5 `t = 2` charts + 100 `t = 3` normalized orbits (1 cut-piece orbit split into 3 sub-pieces + 99 chunked orbits across 10 chunks), **40,060 nodes**. |
| `MixedHub43/CaseT2.lean`, `CertsT2.lean`, `NormalizeT2.lean` | Step 4 (`Hyp.no_b3_eq_0_t2`): 181 normalized orbits across 6 chunks, **16,049 nodes** (0 cuts). |
| `MixedHub43/CaseT3.lean`, `CertsT3_Base.lean`, `CertsT3_00.lean`, `CertsT3_01.lean`, `CertsT3.lean`, `NormalizeT3_A.lean`, `NormalizeT3_B.lean` | Step 9 (`Hyp.no_b3_eq_0_t3`): anchors forced horizontal edge `(10, 14)` and normalizes 1,209 orbits (`747 + 231 + 231` across 39 chunks), **63,206 nodes** (0 cuts). |
| `MixedHub43.lean` | Non-circular 9-step DAG assembly proving `MixedHub43.false_of_43`. Total certificates: **1,507 orbits/charts, 121,263 nodes** across 12 generated modules. |
| `Statements.lean` | Appends `MixedHubResidualGap41`; all 22 prior definitions byte-identical. |
| `Residual.lean` | Adds `card_le_41_of_mixed`, `mixedHubResidualGap43_of_41`, `mixedHubResidualGap_of_41`, `mixedHubTheorem_of_small_residual41`, `mixedHubTheorem_of_residual41`; all 55 prior theorem signatures byte-identical. |
| `DiameterFour.lean` | Updated umbrella module docstring listing `MixedHub43` and `MixedHubResidualGap41`. |

## VIII.3 Statement fidelity

A Python extractor compared every `def` block in `Statements.lean` and every `theorem` signature in `Residual.lean` between `dad61bc26` (Part VII head) and `815a80c98` (unchanged in `eb3bda801`):
- `Statements.lean`: `Old defs: 22, New defs: 23. All 22 prior Statements.lean defs byte-for-byte identical. Added defs: ['MixedHubResidualGap41']`.
- `Residual.lean`: `All 55 prior Residual.lean theorem signatures byte-for-byte identical. Added: ['card_le_41_of_mixed', 'mixedHubResidualGap43_of_41', 'mixedHubResidualGap_of_41', 'mixedHubTheorem_of_residual41', 'mixedHubTheorem_of_small_residual41']`.

The new proposition, verbatim from `AxiomAudit8.lean`:

```text
def MathProofs.ErdosGyarfas.DiameterFour.MixedHubResidualGap41.{u} : Prop :=
∀ (V : Type u) [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] (h k : V),
  DiamLE G 4 →
    G.degree h = 4 →
      G.degree k = 5 →
        (∀ (v : V), v ≠ h → v ≠ k → G.degree v = 3) → Fintype.card V = 41 → HasCycleOfLength G 4 ∨ HasCycleOfLength G 8
```

All 11 universe-0 bridge `example`s in `AxiomAudit8.lean` (including all three Part I bridges `singleHubTheorem_of`, `twoDegreeFourTheorem_of`, `mixedHubTheorem_of`, the unconditional S/T bridges, and the new `MixedHubResidualGap41` bridges) type-check cleanly. All 20 Lean identifiers newly cited in `paper.tex` were `#check`ed in Lean (exit 0).

## VIII.4 Certificates and byte-for-byte reproduction

The generator `research/eg-diameter-four-hubs/lean-certificate/certgen.cpp` (sha256 `e2df5c2c12e0c688f1d30d9830186e86a3505e1a7f7b36aef0773615630f6911`) compiles cleanly with `g++ -O2 -std=c++17 -Wall -Wextra` (exit 0, 0 warnings). All five universal modes (`U-S41Hex`, `U-S41H`, `U-T42`, `U-M45`, `U-M43`) were regenerated from scratch into a scratch directory and diffed byte-for-byte (`diff -u`) against all **28** committed generated files:

```text
U-S41Hex 11-12: bulk=58 nodes, p22=189 nodes
U-S41Hex 17-19: bulk=106, p21=14552, p34=18301 nodes  (real 0.156s)
U-S41H: total 5974 nodes across 49 orbits (2 files)    (real 0.025s)
U-T42 GRAND TOTAL: 38463 nodes                         (real 0.176s)
U-M45 total: 10894 nodes                               (real 0.127s)
U-M43 t0: 3 0h3f + 8+1 1h1f, 1948 nodes
U-M43 b3=1: 5 t2 + 100 t3 (1 cut, 10 chunks), 40060 nodes
U-M43 t2: 181 orbits (6 chunks), 16049 nodes
U-M43 t3: 1209 total (747 base + 462 real, 39 chunks), 63206 nodes
U-M43 GRAND TOTAL: 121263 nodes                        (real 10.065s)
Total generated files verified byte-for-byte across all 5 U-* modes: 28, diffs=0
```

Across all of `DiameterFour` there are now **606** generated modules and **9,527** `decide +kernel` evaluations.

## VIII.5 Fresh build (pinned toolchain, empty build directory)

A clean export of `lean/` was extracted with `git archive 815a80c98 lean` into `/root/projects/math/scratch/verify-140-cache/fresh-export/lean` (prebuilt pinned `.lake/packages` hardlinked via `cp -al`, `.lake/build` confirmed absent via `test ! -e`; toolchain `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`):
- Blob verification: `FRESH_EXPORT_BLOB_MATCH=OK files=1015 mismatches=0`.
- Clean build: `time taskset -c 0-7 lake build MathProofs.ErdosGyarfas.DiameterFour` → **`Build completed successfully (1960 jobs)`**, exit **0**, `real 22m39.901s`, `0` non-module-system warnings across all 683 modules.
- After merging `origin/master` (`bf871a338`, PR #318) into `eb3bda801`, `git diff 815a80c98 -- lean/MathProofs/ErdosGyarfas/DiameterFour lean/MathProofs/ErdosGyarfas/DiameterFour.lean` was `0` lines and `lake build MathProofs.ErdosGyarfas.DiameterFour` exited 0 (`1960 jobs`).

## VIII.6 Warnings as errors

Every new or modified Lean file in `MixedHub43/` (all 18 files, both hand-written and generated), `MixedHub43.lean`, `Statements.lean`, `Residual.lean`, and `DiameterFour.lean` (**22** files total) was individually elaborated in the fresh export with `taskset -c 0-7 lake env lean -DwarningAsError=true <file>`: **all 22 exited 0 with zero output** (`ALL_FRESH_BUILD_AND_WERROR_PASSED`).

## VIII.7 Forbidden-token scan

On all **683** `.lean` files of `DiameterFour` in the fresh export:

```sh
grep -nwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial|elab|syntax|run_cmd|initialize|debug" <683 files>
grep -nE "sorryAx|ofReduceBool|skipKernelTC|set_option|Lean\.Elab|Lean\.Meta|@\[" <683 files>
```

**Both scans returned zero matches** (`Scan 1 exit=123, Scan 2 exit=123`).

## VIII.8 `#print axioms` and the 683-module constant sweep

`AxiomAudit8.lean` was run in the fresh export (`lake env lean AxiomAudit8.lean`, exit **0**, `wall=2.75 s maxrss=2148632 KB`):
- `#print axioms` on `MixedHub43.false_of_43`, `card_le_41_of_mixed`, `mixedHubResidualGap43_of_41`, `mixedHubResidualGap_of_41`, `mixedHubTheorem_of_small_residual41`, `mixedHubTheorem_of_residual41`, `singleHubGap`, `twoDegreeFourGap`, `singleHubTheorem_of_dd`, `twoDegreeFourTheorem_of_dd`, `radius_three` all report strictly:
  `depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Full constant sweep via `Lean.collectAxioms` across all **683** `DiameterFour` modules:

```text
modules swept: 683; total constants swept: 38355; axioms=0, opaques=0, unsafe=0, partial=2 [MathProofs.ErdosGyarfas.DiameterFour.Completion.mentions._unsafe_rec, MathProofs.ErdosGyarfas.DiameterFour.SingleHub42F.rimSource._unsafe_rec]; axiom union = [Quot.sound, Classical.choice, propext]; non-standard = 0 []
```

## VIII.9 `leanchecker` replay

`CheckAll8_shard0.lean` through `CheckAll8_shard3.lean` (round-robin balanced: 171, 171, 171, 170 modules, partitioning all **683** `DiameterFour` modules) executed `LeanChecker.replayFromImports` in the fresh export:

```text
leanchecker_start 2026-12-13T04:58:28Z
SHARD 0 rc=0 replayed=171 (shard0 wall=653.31 s maxrss=3940180 KB)
SHARD 1 rc=0 replayed=171 (shard1 wall=685.93 s maxrss=3447728 KB)
SHARD 2 rc=0 replayed=171 (shard2 wall=557.94 s maxrss=3112544 KB)
SHARD 3 rc=0 replayed=170 (shard3 wall=759.01 s maxrss=4104292 KB)
leanchecker_end 2026-12-13T05:11:07Z elapsed=759s total_replayed=683 fail=0
ALL_683_LEANCHECKER_REPLAY=OK
```

Negative control `CheckMissing8.lean` (`MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist`) exited **1** as intended (`object file ... DoesNotExist.olean ... does not exist`).

## VIII.10 Commands

| Step | Command | Exit |
|---|---|---:|
| Generator build & 5-mode universal regeneration | `g++ -O2 -std=c++17 -Wall -Wextra certgen.cpp`, then `U-S41Hex`, `U-S41H`, `U-T42`, `U-M45`, `U-M43` + `diff -u` | 0; 0 diffs across all 28 files (`10.55s`) |
| Statement & theorem fidelity (`dad61bc26` vs `815a80c98`) | Python `def` / `theorem` extractors on `Statements.lean` and `Residual.lean` | 0; 22/22 defs + 55/55 theorems identical; 1 def + 5 theorems added |
| Dossier unchanged check | `git diff dad61bc26 815a80c98 -- research/eg-diameter-four-hubs ':!…/lean-certificate'` | 0; 0 diff lines |
| Fresh export & blob verification | `git archive 815a80c98 lean`, 1,015 `git hash-object` checks | 0; 1,015/1,015 match |
| Fresh build (empty `.lake/build`) | `taskset -c 0-7 lake build MathProofs.ErdosGyarfas.DiameterFour` | 0 (`1,960` jobs, `22m40s`, 0 non-module-system warnings) |
| Warnings as errors | `lake env lean -DwarningAsError=true` on all 22 new/modified files | 0; no output |
| Forbidden-token scans | Both `grep` scans of §VIII.7 on all 683 `DiameterFour` files | no matches (`exit=123`) |
| Axiom audit & 683-module sweep | `lake env lean AxiomAudit8.lean` | 0 (`38,355` constants, `non-standard = 0`) |
| Paper structural & identifier check | Python brace/env/label/ref check + Lean `#check` of all 20 newly cited identifiers | 0 (`71` labels, `57` refs, `0` missing; all 20 checked) |
| Exact kernel replay | `CheckAll8_shard0..3.lean` (`LeanChecker.replayFromImports` on all 683 modules) | 0 (`total_replayed=683`, `fail=0`, `759s`) |
| Replay negative control | `lake env lean CheckMissing8.lean` | 1, as intended |

## VIII.11 CI

The workflow is "Lean Action CI" (`leanprover/lean-action@v1`), building the full repository default target `mathproofs:exe`:

| Head | Event | Run | Result | Created → updated (UTC) |
|---|---|---|---|---|
| `dad61bc26` | push | 49060191759 | success | 2026-12-13 03:10:59 → 03:15:22 |
| `dad61bc26` | pull_request | 49060195403 | success | 2026-12-13 03:11:01 → 03:13:26 |
| `47cc748e4` | push | 49066637081 | success | 2026-12-13 04:26:54 → 05:35:32 |
| `815a80c98` | pull_request | 49066881509 | success | 2026-12-13 04:29:58 → 05:24:04 (`19,892` jobs, `mathproofs:exe` built) |
| `815a80c98` | push | 49066877675 | success | 2026-12-13 04:29:55 → 05:45:02 |

The master-merge commit `eb3bda801` (`49070492158` / `49070489145`) and this receipt commit follow in GitHub Actions.

## VIII.12 Paper

`preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.tex` (sha256 `2f5f10739df43e93ff4b25de356c71f109b8e32629ffc7e88b3160e4357f8c11`) has been updated to match the exact tranche-7 Lean formalization:
- Adds Section `\ref{sec:m43}` ("Mixed hubs at order 43", Theorem `\ref{thm:m43}` = `MixedHub43.false_of_43`, Corollary `\ref{cor:m41}` = `card_le_41_of_mixed`) documenting the non-circular 9-step elimination and all 1,507 orbit/chart certificates (121,263 nodes across 12 generated modules), adds `MixedHubResidualGap41` to Definition `\ref{def:residual}`, extends Theorem `\ref{thm:residual}` with item (13), updates the abstract, Table 1 (status), Table 2 (module map), and Section "What is not proved" to state accurately that order 41 (`MixedHubResidualGap41`) is the sole remaining finite-order residual gap alongside Theorem 5.1.
- Structural checks passed: balanced braces and environments, 71 `\label`s, 57 `\ref`s, 0 missing references, and all 20 newly cited Lean identifiers verified by Lean `#check`.
- **PDF status:** `dominic` has no TeX or Tectonic installation and standing rules forbid fresh software installs without owner permission. Therefore `paper.pdf` remains the verified 24-page Tectonic 0.17.0 build from `274d17a59`, sha256 **`a21a8b3b98ff240220aa51cb9d4a0c1bae18e94461d22e35f049f716cbbfe382`**, pending Tectonic regeneration (`SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs --outdir <dir> paper.tex`) on a TeX-equipped machine.


---

# Part IX: ninth formalization tranche (`math-formalize8r-140`) — Claim M order 41 (`MixedHub41`) and adjacent degree-four hubs for all orders `> 40` (`TwoDegreeFourAdj`) proved unconditionally; `DucoffeDumitruCubic48` eliminated

**Verdict: PARTIAL (headline).** Every finite-order gap case across **all three claims** — **Claim S** (`SingleHubGap`, orders `41`–`46`), **Claim T** (`TwoDegreeFourGap`, nonadjacent hubs at orders `42, 44, 46, 48`, **and** `TwoDegreeFourAdj`, adjacent hubs at orders `42, 44, 46, 48`), and **Claim M** (`MixedHubGap`, orders `41, 43, 45, 47, 49`, completing order `41` via `MixedHub41.false_of_41`) — is now **proved unconditionally in Lean** with kernel-checked certificates. Every finite connected simple graph of diameter at most four and order **`n > 40`** in any of the three profiles is proved unconditionally to contain a `C₄` or a `C₈` (`singleHub_four_or_eight_of_gt_40`, `twoDegreeFour_four_or_eight_of_gt_40_all`, `mixedHub_four_or_eight_of_gt_40`). Moreover, `TwoDegreeFourAdj` eliminates **`DucoffeDumitruCubic48` (Theorem 5.1(3))** completely from all three headline claims (`twoDegreeFourAdjacent_of_dd40`, `twoDegreeFourTheorem_of_dd40`, `allThreeTheorems_of_dd40`). Zero finite-order residual gaps remain; the **sole** remaining unformalized input across all three headline theorems is **`DucoffeDumitruOrder40` (`n ≤ 40`, Theorem 5.1(1))**, plus the committed `paper.pdf` remains the prior 24-page build pending TeX rebuild (§IX.1, §IX.12). No statement or prior theorem signature of Parts I–VIII was changed or weakened (§IX.3).

| Bar item | Result |
|---|---|
| Headline S/T/M unconditional | **Not met (strictly reduced to `n ≤ 40`).** All three headline theorems follow from `DucoffeDumitruOrder40` (`n ≤ 40`, Theorem 5.1(1)) **alone** (`allThreeTheorems_of_dd40`), with **zero** finite-order residual gaps and **without** `DucoffeDumitruCubic48` (Theorem 5.1(3) eliminated, §IX.1). |
| Headline and prior hypotheses not weakened | **Met.** `Statements.lean` has `0` diff lines vs `5a869d199` (all 23 definitions byte-identical); all 60 prior theorem signatures in `Residual.lean` are byte-identical; `TwoDegreeFour42.false_of_42` preserves its exact Prop type (§IX.3). |
| Largest proved increment | **`MixedHub41`** + **`L2Chart`** (34 new Lean modules: `L2Chart`, `MixedHub41`, `Defs`, `Basic`, `CaseT0`, `CaseA2`, `CaseB3T2`, `CaseT2`, `CaseB3T13`, `CaseT3`, plus 24 generated `Certs*`/`Normalize*` modules — **3,585 orbits / 3,592 certificates, 236,092 nodes, 26 cut pieces**) discharging `MixedHubResidualGap41` and `MixedHubGap`; and **`TwoDegreeFourAdj`** + generalized **`TwoDegreeFour42`** (6 new Lean modules: `TwoDegreeFourAdj`, `Order44`, `Order46`, plus 3 generated zero-cut modules `Certs42`, `Certs44`, `Certs46` — **70 certificates, 11,547 nodes**) discharging adjacent degree-four hubs for all orders `> 40` and eliminating `DucoffeDumitruCubic48` (§IX.2). |
| Fresh build, pinned toolchain, empty build directory | **Met.** `git archive 0169861f5 lean` with absent `.lake/build` (toolchain `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`): `lake build MathProofs.ErdosGyarfas.DiameterFour` built all **2,000 jobs** with exit **`0`** (`29m19.56s`, peak RSS **`4.58 GiB`**, `0` non-module-system warnings). `1,220/1,220` tracked `lean/` files verified blob-identical (§IX.5). |
| Warnings as errors | **Met.** All **45** added/modified `DiameterFour` Lean files individually passed `lake env lean -DwarningAsError=true` in the fresh export with exit **`0`** and zero output (§IX.6). |
| No `sorry`, `admit` or `native_decide` | **Met.** Zero matches across all **723** `DiameterFour` files on both forbidden-token scans (`9,932` `decide +kernel` evaluations, §IX.7). |
| `#print axioms` & constant sweep | **Met.** Only `propext`, `Classical.choice`, and `Quot.sound` across all **723** `DiameterFour` modules (**42,089** constants swept, `axioms=0, opaques=0, unsafe=0, non-standard=0`, §IX.8). |
| `leanchecker` replay | **Met.** All **723** `DiameterFour` modules replayed via `LeanChecker.replayFromImports` across 4 balanced shards (`elapsed=985s`, peak shard RSS `4.62 GiB`, `total_replayed=723`, `fail=0`); negative control `DoesNotExist` exited **`1`** as intended (§IX.9). |
| Certificate regeneration | **Met.** `certgen.cpp` (sha256 `99f75fb0…`) compiles cleanly with `g++ -O2 -std=c++17 -Wall -Wextra` (0 warnings) and regenerates all **55** universal modules across all seven `U-*` modes (`U-S41Hex`, `U-S41H`, `U-T42`, `U-M45`, `U-M43`, `U-M41`, `U-TAdj`) with **`0`** byte differences (`~41.5s` total, §IX.4). |
| CI | **Green** on `0169861f5` (`pull_request` run **`49100294889`**, **`20,292` jobs**, `mathproofs:exe` built cleanly in `1h06m42s`) after fixing `CaseB3T2.orbitsB3T2_edge_mask` from a 23.4 GB `decide +kernel` to a 2.17 GB structural proof; also green on `cfd2c1e07` (`49079190653` / `49079186702`). Master-merge commit `7d6439f59` (`0` diff lines in `DiameterFour`) and this receipt commit follow in GitHub Actions (§IX.11). |
| Paper (`paper.tex` / `paper.pdf`) | **`paper.tex` updated; `paper.pdf` stale pending TeX rebuild.** `paper.tex` updated to match Lean exactly (`9a91f7d4…`, pure ASCII, `77` labels, `224` refs, `0` missing, all `46` newly cited Lean identifiers `#check`-verified). Committed `paper.pdf` remains the verified 24-page Tectonic 0.17.0 build from `274d17a59`, sha256 `a21a8b3b98ff240220aa51cb9d4a0c1bae18e94461d22e35f049f716cbbfe382` (no TeX/Tectonic installed on `dominic`; fresh installs prohibited without owner permission, §IX.12). |

**Run details**
- Lane: `math-formalize8r-140` (Antigravity sole writer on `dominic`, 2026-12-13 UTC), worktree `/root/projects/math/math-proofs/worktrees/math-verify-140-agy` on `peter/eg-diameter-four-hubs-20261129` (mirrored to `origin/lane/math-verify-140-wip-20261210`).
- Start: PR head `5a869d199c0b3fea2cfa5096a1b5d1a747ca96f9` (Part VIII). `origin/master` moved three times during the session and was merged cleanly as unions each time: PR #142 (`d623013f4` → `cfd2c1e07`), PR #138 (`c8d61c150` → `d92472bf0`), and PR #145 (`c27af0180` → `7d6439f59`).
- Commits on branch since `5a869d199`:
  - `cfd2c1e07b3d5526bd76c107cca5ffb6b298fbf5`: "Merge origin/master (d623013f4, PR #142) into PR #140 branch"
  - `1f888404da83505da66e8040bc7fbcd459743bd6`: "Discharge MixedHubResidualGap41 (order 41) and MixedHubGap unconditionally"
  - `f0f82a9d1aed21a4616c8069eb46a8f501fc407e`: "Eliminate DucoffeDumitruCubic48: prove adjacent degree-four hubs for all orders > 40"
  - `99c22ac9423d667e7e4c734ebd52f5dad4aef1e8`: "docs(diameter-four): sync paper.tex, READMEs, scope doc, and CONTENTS.md for MixedHub41 and TwoDegreeFourAdj"
  - `d92472bf092724d12d9ae55aaabfbdb69937dce9`: "Merge origin/master (c8d61c150, PR #138) into PR #140 branch"
  - `0169861f5c8f4b87f82ca495840140fb3b418abc`: "perf(diameter-four): prove CaseB3T2 orbitsB3T2_edge_mask structurally (23.4 GB -> 2.17 GB)"
  - `7d6439f59aaf170ed6a0e593c0197ee2a46542bd`: "Merge origin/master (c27af0180, PR #145) into PR #140 branch"
  - Receipt commit: this commit adding Part IX to `VERIFY-140.md` (changes no Lean file).
- Dossier integrity: `git diff 5a869d199..7d6439f59 -- research/eg-diameter-four-hubs/ ':!research/eg-diameter-four-hubs/lean-certificate/'` is empty (`0` diff lines).
- Disk guard: root `/dev/sda1` stayed at `118 GiB` free (above `100 GiB` hard floor); workshop volume `/mnt/HC_Volume_107098187` stayed at `547 GiB` free; all temporary scratch/fresh export directories (`fresh9`, `fresh9b`, `certgen-regen9`, `audit9`, `probe41`, `probe_adj`) deleted. PR remains draft, unmerged, no PR comment posted.

## IX.1 The exact remaining gap

Lean now proves unconditionally in `Residual.lean`:
- All finite-order gap cases across all three claims:
  - **S:** `singleHubResidualGap41`, `singleHubResidualGap`, `singleHubGap`, `card_le_40_of_single_hub`, `singleHub_four_or_eight_of_gt_40`;
  - **T (nonadjacent and adjacent):** `twoDegreeFourResidualGap42`, `twoDegreeFourResidualGap`, `twoDegreeFourGap`, `card_le_40_of_two_degree_four`, `twoDegreeFour_four_or_eight_of_gt_40`, `TwoDegreeFourAdj.card_le_40_of_two_degree_four_adj`, `TwoDegreeFourAdj.twoDegreeFour_four_or_eight_of_gt_40_adj`, `card_le_40_of_two_degree_four_all`, `twoDegreeFour_four_or_eight_of_gt_40_all`;
  - **M:** `MixedHub41.false_of_41`, `mixedHubResidualGap41`, `mixedHubResidualGap43`, `mixedHubResidualGap`, `mixedHubGap`, `card_le_40_of_mixed`, `mixedHub_four_or_eight_of_gt_40`.
- Complete elimination of `DucoffeDumitruCubic48` (Theorem 5.1(3)) and reduction of all three headline claims to `DucoffeDumitruOrder40` (`n ≤ 40`) alone:
  - `singleHubTheorem_of_singleHubSmall : SingleHubSmall → SingleHubTheorem`, `singleHubTheorem_of_dd : DucoffeDumitruOrder40 → SingleHubTheorem`;
  - `twoDegreeFourAdjacent_of_dd40 : DucoffeDumitruOrder40 → TwoDegreeFourAdjacent`, `twoDegreeFourTheorem_of_dd40 : DucoffeDumitruOrder40 → TwoDegreeFourTheorem`;
  - `mixedHubTheorem_of_mixedHubSmall : MixedHubSmall → MixedHubTheorem`, `mixedHubTheorem_of_dd : DucoffeDumitruOrder40 → MixedHubTheorem`;
  - `allThreeTheorems_of_dd40 : DucoffeDumitruOrder40 → SingleHubTheorem ∧ TwoDegreeFourTheorem ∧ MixedHubTheorem`.

The sole remaining unformalized mathematical input across the entire PR is strictly:

| Unproved input | Content | Settled outside Lean by |
|---|---|---|
| `DucoffeDumitruOrder40` (`n ≤ 40`, minimum degree `≥ 3`, restricted to S, T, M) | Every nonempty finite simple graph of order `n ≤ 40` and minimum degree at least `3` has a dyadic cycle | Ducoffe–Dumitru Theorem 5.1(1) (arXiv:2609.28594v1, external SAT-modulo-symmetries computation; cannot be discharged by `{C₄, C₈}`-freeness alone because e.g. the 28-vertex Coxeter graph is cubic, diameter 4, and `{C₄, C₈}`-free, requiring a `C₁₆`) |

Zero finite-order residual enumeration propositions remain unformalized, and `DucoffeDumitruCubic48` (Theorem 5.1(3)) is no longer needed.

## IX.2 What is new in Lean (`5a869d199..7d6439f59`, `DiameterFour` delta)

Total `DiameterFour` Lean files increased from `683` at Part VIII to **`723`** (`+40` new modules: `1` `L2Chart` + `33` `MixedHub41` + `6` `TwoDegreeFourAdj`, plus `5` updated modules):

| Module(s) | Content |
|---|---|
| `L2Chart.lean` (1,659 lines) | Shared parameterized layer-two-edge (`horiz₂ = 2, b₂ = b₃ = 0`) chart builder and labelling for both isomorphism types of the 20-vertex radius-three ball: sibling L2 edge `(4, 5)` (`mode = false`, `256`-element automorphism group `l2Aut false`) and cross-branch L2 edge `(4, 6)` (`mode = true`, `64`-element automorphism group `l2Aut true`), with rim-fold geometry and distance lemmas. |
| `MixedHub41/Defs.lean`, `Basic.lean` | Order-41 mixed-hub infrastructure: `Hyp`, `IsW`, `IsWEdgeRoot`, `exists_w_edge`, `identity`, `no_b3_eq_2_of_wedge`, `no_t1_b3_eq_0`, disjoint-fold and branch-coverage lemmas for tree, merged-tree, and L2 charts. |
| `MixedHub41/CaseT0.lean`, `CertsT0_M.lean`, `CertsT0_M22a.lean`, `CertsT0_M22b.lean`, `CertsT0_T.lean`, `NormalizeT0.lean` | Step 1 (`Hyp.no_t0`): `16` universal merged charts (`81,377` nodes, `16` cut pieces) + `66` full-tree orbits (`3` `1+1+1` + `10` `2+1+0` + `53` `2h+1f`; `8,100` nodes). |
| `MixedHub41/CaseA2.lean`, `CertsA2.lean`, `NormalizeA2.lean` | Step 3 (`Hyp.no_a2`, built on `L2Chart`): `100` orbits (`1` `t = 1` + `3` `t = 2` + `96` `t = 3`, 4 chunks; `13,904` nodes). |
| `MixedHub41/CaseB3T2.lean`, `CertsB3T2_Cut.lean`, `CertsB3T2.lean`, `NormalizeB3T2.lean` | Step 4a (`Hyp.no_b3_eq_1_t2`): `102` orbits covered by `109` specs (`2` cut-piece specs with `10` cut pieces + `107` uncut specs across 6 chunks; `53,893` nodes). Commit `0169861f5` proved `orbitsB3T2_edge_mask` structurally via `mRimMask_of_mem_E` instead of a 22,440-way `decide +kernel`, cutting `CaseB3T2.lean` peak RSS from `23.4 GB` (`198.6s`) to `2.17 GB` (`5.36s`). |
| `MixedHub41/CaseT2.lean`, `CertsT2_Base.lean`, `CertsT2_Real.lean`, `CertsT2.lean`, `NormalizeT2_A.lean`, `NormalizeT2_B.lean` | Step 4b (`Hyp.no_b3_eq_0_t2`): `760` orbits (`554` base + `206` real across 21 chunks; `22,671` nodes). |
| `MixedHub41/CaseB3T13.lean`, `CertsB3T13.lean`, `NormalizeB3T13.lean` | Steps 5b & 6 (`Hyp.no_b3_eq_1_t1`, `Hyp.no_b3_eq_1_t3_of_wedge`): `2` `t = 1` charts + `60` `t = 3` orbits across 3 chunks (`7,973` nodes). |
| `MixedHub41/CaseT3.lean`, `CertsT3_Base.lean`, `CertsT3_00.lean`, `CertsT3_01.lean`, `CertsT3.lean`, `NormalizeT3_A.lean`, `NormalizeT3_B.lean`, `NormalizeT3_C.lean` | Step 7 (`Hyp.no_b3_eq_0_t3`): `2,479` orbits (`2,046` base + `433` real across 66 chunks; `48,174` nodes). |
| `MixedHub41.lean` | Non-circular 8-step DAG assembly proving `MixedHub41.false_of_41`. Total: **3,585 orbits (3,592 certificates, 26 cut pieces), 236,092 nodes** across 24 generated modules (`15` `Certs*`, `9` `Normalize*`). |
| `TwoDegreeFour42/{Basic,CaseNot0Tree}.lean`, `TwoDegreeFour42.lean`, `TwoDegreeFourAdj/Certs42.lean` | Drops `¬G.Adj h k` from `TwoDegreeFour42.Hyp`, adds the adjacent-hub `|W| ≥ 19, |S'| ≤ 12` branch in `exists_far_two_nbrs`, dispatches adjacent `t = 2` hubs `(18, 19)` and `(18, 20)` to `Certs42.ref_42_19`/`ref_42_20` (`2` one-node certs), and exports `TwoDegreeFour42.false_of_42_any` while preserving `TwoDegreeFour42.false_of_42`. |
| `TwoDegreeFourAdj/Order44.lean`, `Certs44.lean` | Proves `TwoDegreeFourAdj.false_of_44`: `t = 0` via `Hyp44.false_of_a1` + `1` universal hub-independent certificate `Certs44.ref_44_t0` (`411` nodes), `exists_far_two_nbrs` (`|W| ≥ 21, |S| ≤ 12`), and pure analytical `t = 1` and `t = 2` contradictions. |
| `TwoDegreeFourAdj/Order46.lean`, `Certs46.lean` | Proves `TwoDegreeFourAdj.false_of_46`: `TwoHubs.false_of_sub_two` + same-cone hubs (`1` diff-branch cert + `13` direct + `40` extended same-branch certs) + different-cone fork (`1` `ref_46_fork_24` + `12` `refuted_fork_ext`) = `67` zero-cut certs (`11,134` nodes). |
| `TwoDegreeFourAdj.lean` | Combines `TwoHubs.false_of_top_order` (order 48), `false_of_46`, `false_of_44`, and `TwoDegreeFour42.false_of_42_any` → `card_le_40_of_two_degree_four_adj` and `twoDegreeFour_four_or_eight_of_gt_40_adj` (**70 zero-cut certificates, 11,547 nodes** across 3 generated modules). |
| `Residual.lean`, `DiameterFour.lean` | Appends 13 new theorems (`card_le_40_of_mixed`, `mixedHub_four_or_eight_of_gt_40`, `mixedHubResidualGap41`, `mixedHubResidualGap43`, `mixedHubResidualGap`, `mixedHubGap`, `mixedHubTheorem_of_mixedHubSmall`, `mixedHubTheorem_of_dd`, `card_le_40_of_two_degree_four_all`, `twoDegreeFour_four_or_eight_of_gt_40_all`, `twoDegreeFourAdjacent_of_dd40`, `twoDegreeFourTheorem_of_dd40`, `allThreeTheorems_of_dd40`) and updates umbrella docstring. |

## IX.3 Statement fidelity

Comparison between `5a869d199` (Part VIII head) and `7d6439f59` / `0169861f5`:
- `Statements.lean`: `git diff 5a869d199..HEAD -- lean/MathProofs/ErdosGyarfas/DiameterFour/Statements.lean` is empty (`0` diff lines; all 23 definitions byte-for-byte identical).
- `Residual.lean`: Python theorem-signature extractor reports `Residual old=60 new=73 removed=[] changed=[]` (all 60 prior theorem signatures byte-for-byte identical; 13 theorems added).
- `TwoDegreeFour42.false_of_42`: exact same Prop type (`hnadj` prefixed `_hnadj` for unused-variable hygiene, delegating to `false_of_42_any`).
- All 15 universe-0 bridge `example`s in `AxiomAudit9.lean` (including all three Part I bridges `singleHubTheorem_of`, `twoDegreeFourTheorem_of`, `mixedHubTheorem_of`, all three unconditional gap proofs `singleHubGap`, `twoDegreeFourGap`, `mixedHubGap`, and `allThreeTheorems_of_dd40`) type-check cleanly. All 46 Lean identifiers newly cited in `paper.tex` were `#check`ed in Lean (exit `0`).

## IX.4 Certificates and byte-for-byte reproduction

The generator `research/eg-diameter-four-hubs/lean-certificate/certgen.cpp` (sha256 `99f75fb029709bb873880209923ab7e3576a43c3d336766cbd11c0f8162ea0ec`) compiles cleanly with `g++ -O2 -std=c++17 -Wall -Wextra` (exit `0`, `0` warnings). All seven universal modes (`U-S41Hex`, `U-S41H`, `U-T42`, `U-M45`, `U-M43`, `U-M41`, `U-TAdj`) were regenerated from scratch into a temporary directory and diffed byte-for-byte (`diff -u`) against all **55** committed universal generated files:

```text
=== U-S41Hex ===  (elapsed=0.16s)
U-S41Hex 11-12: bulk=58 nodes, p22=189 nodes
U-S41Hex 17-19: bulk=106, p21=14552, p34=18301 nodes
=== U-S41H ===    (elapsed=0.02s)
U-S41H: total 5974 nodes across 49 orbits (2 files)
=== U-T42 ===     (elapsed=0.18s)
U-T42 GRAND TOTAL: 38463 nodes
=== U-M45 ===     (elapsed=0.13s)
U-M45 total: 10894 nodes
=== U-M43 ===     (elapsed=10.79s)
U-M43 GRAND TOTAL: 121263 nodes
=== U-M41 ===     (elapsed=29.70s)
U-M41 step1a (t=0,b3=1): 16 certs, 81377 nodes
U-M41 step1b (t=0,b3=0): 3 111 + 10 210 + 53 2h1f, 8100 nodes
U-M41 step3 (a2=1): 1 t1 + 3 t2 + 96 t3 (4 chunks), 13904 nodes
U-M41 step4a (b3=1,t=2): 102 orbs (2 cut + 107 uncut, 6 chunks), 53893 nodes
U-M41 step4b (b3=0,t=2): 760 total (554 base + 206 real, 21 chunks), 22671 nodes
U-M41 step5b+6 (b3=1,t1+t3): 2 t1 + 60 t3 (3 chunks), 7973 nodes
U-M41 step7 (b3=0,t=3): 2479 total (2046 base + 433 real, 66 chunks), 48174 nodes
U-M41 GRAND TOTAL: 236092 nodes
=== U-TAdj ===    (elapsed=0.47s)
U-TAdj 42: 2 certs, 2 nodes
U-TAdj 44: 1 universal cert, 411 nodes
U-TAdj 46: 1 diff + 13 direct + 40 ext (4 chunks) + 13 fork, 11134 nodes
U-TAdj GRAND TOTAL: 11547 nodes
REGEN_SUMMARY: total_files=55 total_diffs=0
```

Across all of `DiameterFour` there are now **633** generated modules (`578` legacy per-row + `55` universal `U-*`) and **9,932** `decide +kernel` evaluations.

## IX.5 Fresh build (pinned toolchain, empty build directory)

A clean export of `lean/` was extracted with `git archive 0169861f5 lean` into `/root/projects/math/scratch/verify-140-cache/fresh9b/lean` (prebuilt pinned `.lake/packages` hardlinked via `cp -al`, `.lake/build` confirmed absent via `test ! -e`; toolchain `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`):
- Blob verification: `FRESH_EXPORT_BLOB_MATCH=OK files=1220 mismatches=0`.
- Clean build: `/usr/bin/time -v nice -n 10 taskset -c 0-7 lake build MathProofs.ErdosGyarfas.DiameterFour` → **`Build completed successfully (2000 jobs)`**, exit **`0`**, wall **`29:19.56`**, peak RSS **`4,799,540 KB`** (`4.58 GiB`), **`ZERO non-module-system warnings`** across all 723 modules.
- After merging `origin/master` (`c27af0180`, PR #145) into `7d6439f59`, `git diff 0169861f5 -- lean/MathProofs/ErdosGyarfas/DiameterFour lean/MathProofs/ErdosGyarfas/DiameterFour.lean` was `0` lines and `lake build MathProofs.ErdosGyarfas.DiameterFour` exited `0` (`2,000 jobs`).

## IX.6 Warnings as errors

All **45** added or modified `DiameterFour` Lean files between `5a869d199` and `0169861f5` (`L2Chart.lean`, `MixedHub41.lean`, all 32 `MixedHub41/*.lean`, `TwoDegreeFourAdj.lean`, all 5 `TwoDegreeFourAdj/*.lean`, `TwoDegreeFour42.lean`, `TwoDegreeFour42/{Basic,CaseNot0Tree}.lean`, `Residual.lean`, and `DiameterFour.lean`) were individually elaborated in the fresh export with `lake env lean -DwarningAsError=true <file>`: **all 45 exited `0` with zero output** (`ALL_WERROR_PASSED count=45`).

## IX.7 Forbidden-token scan

On all **723** `.lean` files of `DiameterFour` in the fresh export (`0169861f5`):

```sh
grep -nwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial|elab|syntax|run_cmd|initialize|debug" <723 files>
grep -nE "sorryAx|ofReduceBool|skipKernelTC|set_option|Lean\.Elab|Lean\.Meta|@\[" <723 files>
```

**Both scans returned zero matches** (`scan1_exit=123, scan2_exit=123`).

## IX.8 `#print axioms` and the 723-module constant sweep

`AxiomAudit9.lean` was run in the fresh export (`0169861f5`; `lake env lean AxiomAudit9.lean`, exit **`0`**, `wall=2.96 s maxrss=2238748 KB`):
- `#print axioms` on `radius_three`, `singleHubGap`, `twoDegreeFourGap`, `mixedHubGap`, `MixedHub41.false_of_41`, `card_le_40_of_mixed`, `mixedHub_four_or_eight_of_gt_40`, `TwoDegreeFour42.false_of_42_any`, `TwoDegreeFourAdj.false_of_44`, `TwoDegreeFourAdj.false_of_46`, `TwoDegreeFourAdj.card_le_40_of_two_degree_four_adj`, `TwoDegreeFourAdj.twoDegreeFour_four_or_eight_of_gt_40_adj`, `card_le_40_of_two_degree_four_all`, `twoDegreeFour_four_or_eight_of_gt_40_all`, `singleHubTheorem_of_dd`, `twoDegreeFourAdjacent_of_dd40`, `twoDegreeFourTheorem_of_dd40`, `mixedHubTheorem_of_dd`, and `allThreeTheorems_of_dd40` all report strictly:
  `depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Full constant sweep via `Lean.collectAxioms` across all **723** `DiameterFour` modules:

```text
modules swept: 723; total constants swept: 42089; axioms=0, opaques=0, unsafe=0, partial=2 [MathProofs.ErdosGyarfas.DiameterFour.Completion.mentions._unsafe_rec, MathProofs.ErdosGyarfas.DiameterFour.SingleHub42F.rimSource._unsafe_rec]; axiom union = [Quot.sound, Classical.choice, propext]; non-standard = 0 []
```

## IX.9 `leanchecker` replay

`CheckAll9_shard0.lean` through `CheckAll9_shard3.lean` (round-robin balanced: `181`, `181`, `181`, `180` modules, partitioning all **723** `DiameterFour` modules) executed `LeanChecker.replayFromImports` in the fresh export (`0169861f5`):

```text
SHARD 0 OK: replayed=181 (shard0 wall=885.57 s maxrss=4630572 KB, SHARD_0_RC=0)
SHARD 1 OK: replayed=181 (shard1 wall=984.98 s maxrss=4373092 KB, SHARD_1_RC=0)
SHARD 2 OK: replayed=181 (shard2 wall=717.44 s maxrss=3297700 KB, SHARD_2_RC=0)
SHARD 3 OK: replayed=180 (shard3 wall=969.18 s maxrss=4840156 KB, SHARD_3_RC=0)
leanchecker_elapsed=985s ALL_723_LEANCHECKER_REPLAY=OK
```

Negative control `CheckMissing9.lean` (`MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist`) exited **`1`** as intended (`object file ... DoesNotExist.olean ... does not exist`).

## IX.10 Commands

| Step | Command | Exit |
|---|---|---:|
| Generator build & 7-mode universal regeneration | `g++ -O2 -std=c++17 -Wall -Wextra certgen.cpp`, then `U-S41Hex`, `U-S41H`, `U-T42`, `U-M45`, `U-M43`, `U-M41`, `U-TAdj` + `diff -u` | 0; 0 diffs across all 55 files (`~41.5s`) |
| Statement & theorem fidelity (`5a869d199` vs `0169861f5`) | `git diff` on `Statements.lean` + Python extractor on `Residual.lean` | 0; 23/23 defs + 60/60 theorems identical; 13 theorems added |
| Dossier unchanged check | `git diff 5a869d199..7d6439f59 -- research/eg-diameter-four-hubs/ ':!…/lean-certificate/'` | 0; 0 diff lines |
| Fresh export & blob verification | `git archive 0169861f5 lean`, 1,220 `git hash-object` checks | 0; 1,220/1,220 match |
| Fresh build (empty `.lake/build`) | `nice -n 10 taskset -c 0-7 lake build MathProofs.ErdosGyarfas.DiameterFour` | 0 (`2,000` jobs, `29m19.56s`, `4.58 GiB` peak RSS, `0` non-module-system warnings) |
| Warnings as errors | `lake env lean -DwarningAsError=true` on all 45 added/modified files | 0; no output |
| Forbidden-token scans | Both `grep` scans of §IX.7 on all 723 `DiameterFour` files | no matches (`exit=123`) |
| Axiom audit & 723-module sweep | `lake env lean AxiomAudit9.lean` | 0 (`42,089` constants, `non-standard = 0`) |
| Paper structural & identifier check | Python ASCII/brace/env/label/ref check + Lean `#check` of all 46 newly cited identifiers | 0 (`77` labels, `224` refs, `0` missing; all 46 checked) |
| Exact kernel replay | `CheckAll9_shard0..3.lean` (`LeanChecker.replayFromImports` on all 723 modules) | 0 (`total_replayed=723`, `fail=0`, `985s`) |
| Replay negative control | `lake env lean CheckMissing9.lean` | 1, as intended |

## IX.11 CI

The workflow is "Lean Action CI" (`leanprover/lean-action@v1`), building the full repository default target `mathproofs:exe`:

| Head | Event | Run | Result | Created → updated (UTC) |
|---|---|---|---|---|
| `cfd2c1e07` | push | 49079186702 | success | 2026-12-13 06:56:22 → 06:59:15 |
| `cfd2c1e07` | pull_request | 49079190653 | success | 2026-12-13 06:56:25 → 06:59:40 |
| `f0f82a9d1` | push | 49090552978 | failure (runner OOM on `CaseB3T2` 23.4 GB `decide +kernel`, fixed in `0169861f5`) | 2026-12-13 09:04:26 → 10:33:35 |
| `d92472bf0` | pull_request | 49091278390 | failure (same `CaseB3T2` runner OOM, fixed in `0169861f5`) | 2026-12-13 09:12:06 → 10:52:15 |
| `0169861f5` | pull_request | 49100294889 | **success** (`20,292` jobs, `mathproofs:exe` built cleanly) | 2026-12-13 10:49:08 → 11:55:50 |

The `push` run on `0169861f5` (`49100291467`), the PR #145 master-merge commit `7d6439f59`, and this receipt commit follow in GitHub Actions.

## IX.12 Paper

`preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.tex` (sha256 `9a91f7d434e3d632c6cf3b611068ee2cfec9f4058dbab2bc7b08533396694f71`) has been updated to match the exact tranche-8r Lean formalization:
- Adds Section `\ref{sec:m41}` ("Mixed hubs at order 41", Theorem `\ref{thm:m41}` = `MixedHub41.false_of_41`, Corollary `\ref{cor:m40}` = `card_le_40_of_mixed`, `mixedHub_four_or_eight_of_gt_40`, `mixedHubGap`) and Section `\ref{sec:tadj}` ("Adjacent degree-four hubs at orders above 40", Theorem `\ref{thm:tadj}` = `TwoDegreeFourAdj.card_le_40_of_two_degree_four_adj`, Corollary `\ref{cor:tadj}` = `card_le_40_of_two_degree_four_all`, `twoDegreeFourAdjacent_of_dd40`); extends Theorem `\ref{thm:residual}` with items (14)–(15); updates the abstract, Table 1 (status), Table 2 (module map), and Section "What is not proved" to state accurately that every finite-order gap across S, T (adjacent and nonadjacent), and M is proved unconditionally in Lean and that `DucoffeDumitruOrder40` (`n ≤ 40`, Theorem 5.1(1)) is the sole remaining unformalized input.
- Structural checks passed: pure ASCII (`0` non-ASCII lines), balanced braces and environments, `77` `\label`s, `224` `\ref`s, `0` missing references, and all `46` newly cited Lean identifiers verified by Lean `#check`.
- **PDF status:** `dominic` has no TeX or Tectonic installation and standing rules forbid fresh software installs without owner permission. Therefore `paper.pdf` was **not** regenerated on `dominic`; the committed `paper.pdf` remains the verified **24-page** Tectonic 0.17.0 build from `274d17a59` (through `SingleHub42`), `184,501` bytes, sha256 **`a21a8b3b98ff240220aa51cb9d4a0c1bae18e94461d22e35f049f716cbbfe382`**, pending Tectonic regeneration (`SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs --outdir <dir> paper.tex`) on a TeX-equipped host.

---

# Part X: tenth formalization tranche (`math-formalize9r-140`) — Ducoffe–Dumitru Sections 2–4, analytical `n ≤ 9`, unconditional Royle's theorem `n ≤ 15`, and `SingleHub40` / `SingleHub39` (`S ≤ 38`, `M ≤ 39`)

**Verdict: PARTIAL (headline).** Full discharge of `DucoffeDumitruOrder40` (`n ≤ 40`, minimum degree `≥ 3`, Ducoffe–Dumitru `arXiv:2609.28594v1` Theorem 5.1(1)) is out of reach for direct Lean-kernel replay (Section 5 of `arXiv:2609.28594v1` ran ~5.2 core-days of CaDiCaL + Glasgow + SMS without emitted proof logs, `220,309s` for `n = 40` alone, and general orders `n ≥ 16` require `C₁₆` and beyond). This tranche therefore delivers the **largest proved increment from both ends of the `n ≤ 40` window**, without weakening or overclaiming:

1. **Low-order end (general graphs with `δ ≥ 3`, `DucoffeDumitru`):** complete formalization of **Sections 2–4 of Ducoffe–Dumitru** (`arXiv:2609.28594v1`: Lemma 2.1, Corollary 2.2, Theorem 2.3 [all 7 parts], Corollary 2.4, Lemma 3.1, Lemma 3.2 [all 5 Royle reductions], Theorem 3.3, Proposition 3.4, Lemma 3.5 + `h = 4` sharpening, Corollary 3.6, Theorem 3.7 `3h + 3 ≤ n`, Theorem 3.8, Theorems 4.2 and 4.4), a pure analytical proof of `C₄` existence for **`n ≤ 9`** (`SmallOrders.hasCycleOfLength_four_of_le_9`), and a full **unconditional proof of Royle's theorem `n ≤ 15`** (`DucoffeDumitru.hasDyadicCycle_of_le_15`, `IsMinCounterexample.sixteen_le_card`, backed by `115` degree-sequence cases and `720,972` kernel-checked certificate nodes across `17` shards in `Royle15`).
2. **High-order end (profile bounds below `40`):** **`SingleHub40`** (`n = 40`, `155,499` nodes) and **`SingleHub39`** (`n = 39`, `32,836` nodes) push Claim S's unconditional `{C₄, C₈}` threshold down from `n > 40` to **`n > 38`** (`card_le_38_of_single_hub`, `singleHub_four_or_eight_of_gt_38`), and parity (`card_odd_of_mixed`) pushes Claim M's unconditional `{C₄, C₈}` threshold from `n > 40` to **`n > 39`** (`card_le_39_of_mixed`, `mixedHub_four_or_eight_of_gt_39`). Claim T (both nonadjacent and adjacent hubs) remains unconditional for **`n > 40`**.
3. **Exact tightened minimal-counterexample residual:** All three headline claims follow in Lean from **`DucoffeDumitruMin 15 40`** (specifically `DucoffeDumitruMin 15 38` for S via `singleHubTheorem_of_ddMin38`, `DucoffeDumitruMin 15 39` for M via `mixedHubTheorem_of_ddMin39`, and `DucoffeDumitruMin 15 40` for T and all three together via `twoDegreeFourTheorem_of_ddMin40`, `allThreeTheorems_of_ddMin40`, and `allThreeTheorems_of_reduced`, which exposes every Sections 2–3 structural constraint via `DucoffeDumitru.IsReducedMinCounterexample`).

No statement or prior theorem signature of Parts I–IX was changed or weakened (§X.3). The committed `paper.pdf` remains the prior 24-page build pending TeX rebuild on a TeX-equipped host (§X.12).

| Bar item | Result |
|---|---|
| Headline S/T/M unconditional | **Not met (strictly tightened to `16 ≤ n ≤ 38/39/40`).** Proved unconditionally for `n ≤ 15` (any `δ ≥ 3`), `n > 38` in S, `n > 39` in M, and `n > 40` in T (adjacent or nonadjacent). Sole remaining mathematical gap: `DucoffeDumitruMin 15 40` (`16 ≤ n ≤ 38` for S, `16 ≤ n ≤ 39` for M, `16 ≤ n ≤ 40` for T; §X.1). |
| Headline and prior hypotheses not weakened | **Met.** `Statements.lean` has `0` diff lines vs `5aaccc6bb` (all 23 definitions byte-identical); all 73 prior theorem signatures in `Residual.lean` are byte-identical (10 theorems appended, 83 total; §X.3). |
| Largest proved increment | **`DucoffeDumitru`** (`27` new Lean modules: `Basic`, `Doubling`, `Connectivity`, `Conjectures`, `SmallOrders`, `Cert`, `Royle15`, `Royle15/Defs`, `Royle15/{Certs00..Certs16,All}`, plus umbrella `DucoffeDumitru.lean` — `115` degree-sequence cases, **`720,972` nodes**), **`SingleHub40`** (`13` new modules — **`155,499` nodes**), and **`SingleHub39`** (`10` new modules — **`32,836` nodes**): `+50` new Lean modules (`773` total in `DiameterFour`), `+909,307` certificate nodes (§X.2). |
| Fresh build, pinned toolchain, empty build directory | **Met.** `git archive 6a1b9bdc1 lean` with absent `.lake/build` (toolchain `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`): `lake build MathProofs.ErdosGyarfas.DiameterFour` built all **2,051 jobs** with exit **`0`** (`21m28.87s`, peak RSS **`4.57 GiB`** [`4,787,244 KB`], `0` non-module-system warnings). `1,314/1,314` tracked `lean/` files verified blob-identical (§X.5). |
| Warnings as errors | **Met.** All **52** added/modified `DiameterFour` Lean files individually passed `lake env lean -DwarningAsError=true` in the fresh export with exit **`0`** and zero output (§X.6). |
| No `sorry`, `admit` or `native_decide` | **Met.** Zero matches across all **773** `DiameterFour` files on both strict forbidden-token `grep` scans and Python comment-stripped AST/token scan (`10,518` `decide +kernel` evaluations, §X.7). |
| `#print axioms` & constant sweep | **Met.** Only `propext`, `Classical.choice`, and `Quot.sound` across all **773** `DiameterFour` modules (**46,044** constants swept, `custom_axioms=0, opaques=0, unsafe=0, bad_axioms=0`, §X.8). |
| `leanchecker` replay (1-core pinned) | **Met.** All **773** `DiameterFour` modules replayed via `Lean.replayFromImports` (`import LeanChecker`), **strictly pinned to 1 core** (`taskset -c 0`, CPU `99%`, wall `55m43.68s`, peak RSS `4.70 GiB` [`4,930,564 KB`], `ALL_773_LEANCHECKER_REPLAY=OK`, exit `0`); negative control `DoesNotExist` exited **`1`** as intended (§X.9). |
| Certificate regeneration | **Met.** `certgen.cpp` (sha256 `106dee5e…`) compiles cleanly with `g++ -O2 -std=c++17 -Wall -Wextra` (0 warnings) and deterministically regenerates all `37` new generated modules (`U-DD15`, `U-S40`, `U-S39`) plus spot-checked `U-TAdj` (`3` modules) with **`0`** byte differences (`23s`, §X.4). |
| CI | **Green** on `6a1b9bdc1` — BOTH `pull_request` (run **`49124023355`**, job `151111558595`, **`20,476` jobs**, `mathproofs:exe` built in `13m19s`) AND `push` (run **`49124019485`**, `success`); also green on `f38b8773e` (`49123511987`), `ea0963d93` (`49123249257`), and `00df79948` (`49119503694` / `49119498902`). Master-merge commit `adbf0924a` (PR #296, `0` diff lines in `DiameterFour`) and this receipt commit follow in GitHub Actions (§X.11). |
| Paper (`paper.tex` / `paper.pdf`) | **`paper.tex` updated; `paper.pdf` stale pending TeX rebuild.** `paper.tex` updated to match Lean exactly (`05dafb75…`, pure ASCII, `2,328` lines, `83` labels, `69` unique refs, `0` missing, all `54` newly cited Lean identifiers `#check`-verified). Committed `paper.pdf` remains the verified **24-page** Tectonic 0.17.0 build from `274d17a59`, `184,501` bytes, sha256 `a21a8b3b98ff240220aa51cb9d4a0c1bae18e94461d22e35f049f716cbbfe382` (no TeX/Tectonic installed on `dominic`; fresh installs prohibited without owner permission, §X.12). |

**Run details**
- Lane: `math-formalize9r-140` (Antigravity sole writer on `dominic`, 2026-12-13 UTC), worktree `/root/projects/math/math-proofs/worktrees/math-verify-140-agy` on `peter/eg-diameter-four-hubs-20261129` (mirrored to `origin/lane/math-verify-140-wip-20261210`).
- Start: PR head `5aaccc6bb` (Part IX). `origin/master` moved twice during the session and was merged cleanly as unions both times: PR #144 (`992c75ee9` → `1ba058f6a`) and PR #296 (`26614aa2e` → `adbf0924a`, resolving `CONTENTS.md` header cleanly as a union).
- Commits on branch since `5aaccc6bb`:
  - `9a6cde6a0`: "wip(eg-diameter-four): formalize Ducoffe-Dumitru Sections 2-4 and analytical n<=9"
  - `00df79948`: "ErdosGyarfas: formalize Royle n<=15 and DucoffeDumitru umbrella (PR #140 tranche 9r)"
  - `ea0963d93`: "Formalize SingleHub40 (n = 40) and SingleHub39 (n = 39) order bounds"
  - `1ba058f6a`: "Merge remote-tracking branch 'origin/master' into peter/eg-diameter-four-hubs-20261129" (PR #144)
  - `f38b8773e`: "Wire DucoffeDumitru, SingleHub40, and SingleHub39 into Residual and DiameterFour"
  - `6a1b9bdc1`: "Update CONTENTS.md, docs, and paper.tex for DucoffeDumitru, Royle n<=15, and SingleHub40/39"
  - `adbf0924a`: "Merge remote-tracking branch 'origin/master' into peter/eg-diameter-four-hubs-20261129" (PR #296; `0` diffs in `DiameterFour/`)
  - Receipt commit: this commit adding Part X to `VERIFY-140.md` (changes no Lean file).
- Dossier integrity: `git diff 5aaccc6bb..HEAD -- research/eg-diameter-four-hubs/ ':!research/eg-diameter-four-hubs/lean-certificate/'` is empty (`0` diff lines).
- Disk guard: root `/dev/sda1` stayed at `117 GiB` free (above `100 GiB` hard floor); workshop volume `/mnt/HC_Volume_107098187` stayed at `538 GiB` free; all temporary scratch/fresh export directories (`/root/projects/math/scratch/verify-140-cache/`) deleted. PR remains draft, unmerged, no PR comment posted.

## X.1 The exact remaining gap

Lean now proves unconditionally across `DucoffeDumitru` and `Residual`:
- **All graphs of minimum degree `≥ 3` and order `n ≤ 15`:** `DucoffeDumitru.hasCycleOfLength_four_of_le_9` (analytical `C₄` for `n ≤ 9`) and `DucoffeDumitru.hasDyadicCycle_of_le_15` / `IsMinCounterexample.sixteen_le_card` (Royle's theorem `n ≤ 15`).
- **Complete Ducoffe–Dumitru Sections 2–4 structural theory** on every minimal counterexample (`DucoffeDumitru.IsReducedMinCounterexample`).
- **Profile `{C₄, C₈}` thresholds:**
  - **S:** `n > 38` (`SingleHub40.false_of_40`, `SingleHub39.false_of_39`, `card_le_38_of_single_hub`, `singleHub_four_or_eight_of_gt_38`, plus `singleHubGap`);
  - **M:** `n > 39` (`card_le_39_of_mixed`, `mixedHub_four_or_eight_of_gt_39`, plus `mixedHubGap`);
  - **T (adjacent and nonadjacent):** `n > 40` (`card_le_40_of_two_degree_four_all`, `twoDegreeFour_four_or_eight_of_gt_40_all`, plus `twoDegreeFourGap`).
- **Tightened headline reductions:**
  - `singleHubTheorem_of_ddMin38 : DucoffeDumitruMin 15 38 → SingleHubTheorem`
  - `mixedHubTheorem_of_ddMin39 : DucoffeDumitruMin 15 39 → MixedHubTheorem`
  - `twoDegreeFourTheorem_of_ddMin40 : DucoffeDumitruMin 15 40 → TwoDegreeFourTheorem`
  - `allThreeTheorems_of_ddMin40 : DucoffeDumitruMin 15 40 → SingleHubTheorem ∧ TwoDegreeFourTheorem ∧ MixedHubTheorem`
  - `allThreeTheorems_of_reduced` (same conclusion from excluding `DucoffeDumitru.IsReducedMinCounterexample` on `16 ≤ n ≤ 40`).

The sole remaining unformalized mathematical input is strictly:

| Unproved input | Content | Settled outside Lean by |
|---|---|---|
| `DucoffeDumitruMin 15 40` (`16 ≤ n ≤ 38` for S, `16 ≤ n ≤ 39` for M, `16 ≤ n ≤ 40` for T) | Nonexistence of a lexicographically minimal Erdős–Gyárfás counterexample on `Fin n` for `16 ≤ n ≤ 40` (already constrained by all Sections 2–3 properties in `IsReducedMinCounterexample`) | Ducoffe–Dumitru Theorem 5.1(1), Section 5 (`arXiv:2609.28594v1`, ~5.2 core-days of CaDiCaL + Glasgow + SMS without proof logs; requires `C₁₆`+ since e.g. the 28-vertex Coxeter graph is cubic, diameter 4, and `{C₄, C₈}`-free) |

## X.2 What is new in Lean (`5aaccc6bb..adbf0924a`, `DiameterFour` delta)

Total `DiameterFour` Lean files increased from `723` at Part IX to **`773`** (`+50` new modules: `27` `DucoffeDumitru` + `13` `SingleHub40` + `10` `SingleHub39`, plus updated `Residual.lean` and `DiameterFour.lean`):

| Module(s) | Content |
|---|---|
| `DucoffeDumitru/Basic.lean` | `IsCounterexample`, `IsMinCounterexample`, `exists_min_counterexample`, `IsTwoDegenerate`, Lemma 3.1 (`edges_le_of_two_degenerate`), Lemma 3.2 (all 5 Royle reductions: `no_high_high_adj`, `no_proper_subgraph_min_deg_three`, `exists_low_adj_of_low`, `two_degenerate_induce_compl`, `exists_low_vertex`), Theorem 3.3 (`edges_le_two_mul_sub_two`), Proposition 3.4 (`two_mul_card_le_three_mul_low`). |
| `DucoffeDumitru/Doubling.lean` | `doublingGraph`, Lemma 3.5 (`card_lowVertsOf_two_le` + `h = 4` sharpening `card_lowVertsOf_two_le_four_of_high_eq_four`), Corollary 3.6 (`lowVerts_ne_lowVertsOf_two`), Theorem 3.7 (`three_mul_high_add_three_le`: `3h + 3 ≤ n`), Theorem 3.8 (`no_dyadic_subdivision`). |
| `DucoffeDumitru/Connectivity.lean` | Lemma 2.1 (`edge_in_dyadic_plus_one_cycle`), Corollary 2.2 (`connected`, `not_isBridge`, `isEdgeConnected_two`), Theorem 2.3 (`cut_vertex_structure`, all 7 parts via vertex-gluing `glueAt`), Corollary 2.4 (`biconnected_of_even`). |
| `DucoffeDumitru/Conjectures.lean` | Theorem 4.2 (`conjecture41_iff_erdosGyarfas`) and Theorem 4.4 (`conjecture43_iff_bipartite_erdosGyarfas`). |
| `DucoffeDumitru/SmallOrders.lean` | Degree/matching bounds (`one_add_two_mul_degree_le`, `two_add_two_mul_degree_le_of_odd`) and pure analytical `C₄` proof for `n ≤ 9` (`hasCycleOfLength_four_of_le_9`, `IsMinCounterexample.ten_le_card`). |
| `DucoffeDumitru/Cert.lean`, `Royle15.lean`, `Royle15/{Defs,Certs00..Certs16,All}.lean` | Dedicated minimal-counterexample certificate checker and unconditional Royle's theorem `n ≤ 15` (`hasDyadicCycle_of_le_15`, `IsMinCounterexample.sixteen_le_card`): `115` degree-sequence cases (`6` `h = 0`, `14` `h = 1`, `80` `h = 2`, `15` `h = 3`), `18` generated modules, **`720,972` nodes**. |
| `DucoffeDumitru.lean` | Umbrella exporting `DucoffeDumitruMin`, `ducoffeDumitruMin_mono`, `IsReducedMinCounterexample`, `IsMinCounterexample.isReduced`, `hasDyadicCycle_of_ddMin`, `ducoffeDumitruOrder40_of_min15`, `ducoffeDumitruOrder40_of_reduced`. |
| `SingleHub40.lean`, `SingleHub40/{Defs,CertsA2_00..04,CertsA2,CertsB3_00,CertsB3,NormalizeB3,CertsTight,NormalizeTight}.lean` | `SingleHub40.false_of_40`: `a₂ = 1` (`7` bucketed `L2Chart` universal certs across `5` shards, `34` `.hole` cut pieces, `126,847` nodes), `b₃ = 1` (`17` orbits: `12` `1h0f` + `5` `0h2f`, `2` `.hole` cut pieces, `17,998` nodes), and `FarTight` (`28` `2h2f` orbits with `1` `.hole` cut piece [`6,384` nodes] + `160` `3h0f` orbits [`4,270` nodes]). `11` generated modules, **`155,499` nodes**. |
| `SingleHub39.lean`, `SingleHub39/{Defs,CertsA2_00,CertsA2,NormalizeA2,CertsB3_00,CertsB3,NormalizeB3,CertsTight,NormalizeTight}.lean` | `SingleHub39.false_of_39`: `a₂ = 1` (`4` `0h1f` orbits, `590` nodes), `b₃ = 1` (`47` orbits: `41` `1h1f` + `6` `0h3f`, `1` `.hole` cut piece, `22,037` nodes), and `FarTight` (`290` `3h1f` orbits, `10,209` nodes). `8` generated modules, **`32,836` nodes**. |
| `Residual.lean`, `DiameterFour.lean` | Appends 10 new theorems (`card_le_39_of_single_hub`, `card_le_38_of_single_hub`, `singleHub_four_or_eight_of_gt_38`, `card_le_39_of_mixed`, `mixedHub_four_or_eight_of_gt_39`, `singleHubTheorem_of_ddMin38`, `mixedHubTheorem_of_ddMin39`, `twoDegreeFourTheorem_of_ddMin40`, `allThreeTheorems_of_ddMin40`, `allThreeTheorems_of_reduced`) and updates umbrella docstring. |

## X.3 Statement fidelity

Comparison between `5aaccc6bb` (Part IX head) and `6a1b9bdc1` / `adbf0924a`:
- `Statements.lean`: `git diff 5aaccc6bb HEAD -- lean/MathProofs/ErdosGyarfas/DiameterFour/Statements.lean` is empty (`0` diff lines; all 23 definitions byte-for-byte identical).
- `Residual.lean`: Python theorem-signature extractor reports `Old Residual theorems: 73, New Residual theorems: 83` — `ALL_PRIOR_RESIDUAL_SIGNATURES_BYTE_IDENTICAL` (all 73 prior theorem signatures byte-for-byte identical; 10 theorems appended).
- All 54 newly cited Lean identifiers in `paper.tex` were `#check`-verified in `AxiomAudit10.lean` (exit `0`).

## X.4 Certificates and byte-for-byte reproduction

The generator `research/eg-diameter-four-hubs/lean-certificate/certgen.cpp` (sha256 `106dee5eda26e0531506c78ab546159b9211d5aa66e14b19493a52d2580178ab`) compiles cleanly with `g++ -O2 -std=c++17 -Wall -Wextra` (exit `0`, `0` warnings). All three new universal modes (`U-DD15`, `U-S40`, `U-S39`) plus spot-checked `U-TAdj` were regenerated from scratch into a temporary directory and diffed byte-for-byte (`diff -ru --exclude=Defs.lean` / `diff -u`) against all **40** corresponding committed generated files:

```text
U-DD15 GRAND TOTAL: 115 cases (6 h0, 14 h1, 80 h2, 15 h3), 720972 nodes, 17 files
U-S40 A2 TOTAL: 126847 nodes (5 shards)
U-S40 B3: 12 1h0f orbits + 5 0h2f orbits = 17 total
U-S40 B3 TOTAL: 17998 nodes (1 shards)
U-S40 Tight: 28 2h2f (1 cut, 6384 nodes) + 160 3h0f (0 cut, 4270 nodes)
U-S40 GRAND TOTAL: 155499 nodes
U-S39 A2: 4 orbits, 590 nodes (1 shards)
U-S39 B3: 41 1h1f orbits + 6 0h3f orbits = 47 total, 22037 nodes (1 shards)
U-S39 Tight: 290 3h1f (0 cut, 10209 nodes)
U-S39 GRAND TOTAL: 32836 nodes
U-TAdj GRAND TOTAL: 11547 nodes
ALL_REGEN_ZERO_DIFF (23s)
```

Across all of `DiameterFour` there are now **670** generated modules (`578` legacy per-row + `92` universal `U-*`) and **10,518** `decide +kernel` evaluations.

## X.5 Fresh build (pinned toolchain, empty build directory)

A clean export of `lean/` was extracted with `git archive 6a1b9bdc1 lean` into `/root/projects/math/scratch/verify-140-cache/fresh-9r/lean` (prebuilt pinned `.lake/packages` symlinked, `.lake/build` absent; toolchain `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`):
- Blob verification: `FRESH_EXPORT_BLOB_MATCH: 1314 files match HEAD`.
- Clean build: `/usr/bin/time -v lake build MathProofs.ErdosGyarfas.DiameterFour` → **`Build completed successfully (2051 jobs)`**, exit **`0`**, wall **`21:28.87`** (`13180.13s` user, `3135.94s` sys), peak RSS **`4,787,244 KB`** (`4.57 GiB`), **`ZERO_NON_MODULE_WARNINGS`** across all 773 modules.
- After merging `origin/master` (`26614aa2e`, PR #296) into `adbf0924a`, `git diff 6a1b9bdc1 HEAD -- lean/MathProofs/ErdosGyarfas/DiameterFour lean/MathProofs/ErdosGyarfas/DiameterFour.lean` was empty (`0` lines) and `lake build MathProofs.ErdosGyarfas.DiameterFour` exited `0` (`2,051 jobs`).

## X.6 Warnings as errors

All **52** added or modified `DiameterFour` Lean files between `5aaccc6bb` and `6a1b9bdc1` (`DiameterFour.lean`, `Residual.lean`, `DucoffeDumitru.lean`, all `7` `DucoffeDumitru/*.lean`, all `19` `DucoffeDumitru/Royle15/*.lean`, `SingleHub40.lean`, all `12` `SingleHub40/*.lean`, `SingleHub39.lean`, and all `9` `SingleHub39/*.lean`) were individually elaborated in the fresh export with `lake env lean -DwarningAsError=true <file>`: **all 52 exited `0` with zero output** (`WARNING_AS_ERROR_ALL_52_PASS`, `9m44s`).

## X.7 Forbidden-token scan

On all **773** `.lean` files of `DiameterFour`:
- Strict `grep` scans matching §IX.7:
  - `grep -rnwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial|elab|syntax|run_cmd|initialize|debug" lean/MathProofs/ErdosGyarfas/DiameterFour lean/MathProofs/ErdosGyarfas/DiameterFour.lean` → **zero matches** (`SCAN1_RC=1`).
  - `grep -rnE "sorryAx|ofReduceBool|skipKernelTC|set_option|Lean\.Elab|Lean\.Meta|@\[" lean/MathProofs/ErdosGyarfas/DiameterFour lean/MathProofs/ErdosGyarfas/DiameterFour.lean` → **zero matches** (`SCAN2_RC=1`).
- Comment-stripped Python scan across all 773 files: `Scanned 773 files, code hits: 0` (`FORBIDDEN_TOKEN_SCAN_ZERO_HITS`).

## X.8 `#print axioms` and the 773-module constant sweep

`AxiomAudit10.lean` was run in the fresh export (`6a1b9bdc1`; `lake env lean AxiomAudit10.lean`, exit **`0`**):
- `#print axioms` on all 30 headline and newly added theorems (`radius_three`, `singleHubGap`, `twoDegreeFourGap`, `mixedHubGap`, `TwoDegreeFourAdj.card_le_40_of_two_degree_four_adj`, `allThreeTheorems_of_dd40`, `SingleHub40.false_of_40`, `SingleHub39.false_of_39`, `card_le_39_of_single_hub`, `card_le_38_of_single_hub`, `singleHub_four_or_eight_of_gt_38`, `card_le_39_of_mixed`, `mixedHub_four_or_eight_of_gt_39`, `DucoffeDumitru.IsMinCounterexample.cut_vertex_structure`, `biconnected_of_even`, `edges_le_two_mul_sub_two`, `three_mul_high_add_three_le`, `no_dyadic_subdivision`, `conjecture41_iff_erdosGyarfas`, `conjecture43_iff_bipartite_erdosGyarfas`, `hasCycleOfLength_four_of_le_9`, `hasDyadicCycle_of_le_15`, `sixteen_le_card`, `ducoffeDumitruOrder40_of_min15`, `ducoffeDumitruOrder40_of_reduced`, `singleHubTheorem_of_ddMin38`, `mixedHubTheorem_of_ddMin39`, `twoDegreeFourTheorem_of_ddMin40`, `allThreeTheorems_of_ddMin40`, `allThreeTheorems_of_reduced`) report strictly:
  `depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Full constant sweep via `Lean.collectAxioms` across all **773** `DiameterFour` modules:

```text
SWEEP_MODULES=773
SWEEP_CONSTANTS=46044
SWEEP_SEEN_AXIOMS=[Quot.sound, Classical.choice, propext]
SWEEP_CUSTOM_AXIOMS=0
SWEEP_OPAQUES=0
SWEEP_UNSAFES=0
SWEEP_BAD_AXIOMS=0
AXIOM_SWEEP_PASS
```

## X.9 `leanchecker` replay (strictly pinned to 1 core)

`CheckAll10.lean` executed `Lean.replayFromImports` (`import LeanChecker`) sequentially over all **773** `DiameterFour` modules in the fresh export (`6a1b9bdc1`), **strictly pinned to 1 CPU core** (`taskset -c 0`):

```text
/usr/bin/time -v taskset -c 0 lake env lean /root/projects/math/scratch/verify-140-cache/CheckAll10.lean
...
REPLAY_PROGRESS=750/773 last=MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44.ChartA.Rows04
REPLAY_PROGRESS=773/773 last=MathProofs.ErdosGyarfas.DiameterFour
ALL_773_LEANCHECKER_REPLAY=OK
User time (seconds): 2785.30
System time (seconds): 532.41
Percent of CPU this job got: 99%
Elapsed (wall clock) time (h:mm:ss or m:ss): 55:43.68
Maximum resident set size (kbytes): 4930564
Exit status: 0
```

Negative control `CheckMissing10.lean` (`MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist`, also pinned with `taskset -c 0`) exited **`1`** as intended (`object file '.../DoesNotExist.olean' of module MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist does not exist`).

## X.10 Commands

| Step | Command | Exit |
|---|---|---:|
| Generator build & regeneration | `g++ -O2 -std=c++17 -Wall -Wextra certgen.cpp`, then `U-DD15`, `U-S40`, `U-S39`, `U-TAdj` + `diff -ru` | 0; 0 diffs across 40 files (`23s`) |
| Statement & theorem fidelity (`5aaccc6bb` vs `6a1b9bdc1`) | `git diff` on `Statements.lean` + Python extractor on `Residual.lean` | 0; 23/23 defs + 73/73 prior theorems identical; 10 theorems added |
| Dossier unchanged check | `git diff 5aaccc6bb..HEAD -- research/eg-diameter-four-hubs/ ':!…/lean-certificate/'` | 0; 0 diff lines |
| Fresh export & blob verification | `git archive 6a1b9bdc1 lean`, 1,314 `git hash-object` checks | 0; 1,314/1,314 match |
| Fresh build (empty `.lake/build`) | `/usr/bin/time -v lake build MathProofs.ErdosGyarfas.DiameterFour` | 0 (`2,051` jobs, `21m28.87s`, `4.57 GiB` peak RSS, `0` non-module-system warnings) |
| Warnings as errors | `lake env lean -DwarningAsError=true` on all 52 added/modified files | 0; no output (`9m44s`) |
| Forbidden-token scans | Both strict `grep` scans (§X.7) + Python comment-stripped scan on all 773 files | 0 matches (`SCAN1_RC=1`, `SCAN2_RC=1`) |
| Axiom audit & 773-module sweep | `lake env lean AxiomAudit10.lean` | 0 (`773` modules, `46,044` constants, `bad=0`, `AXIOM_SWEEP_PASS`) |
| Paper structural & identifier check | Python ASCII/brace/env/label/ref check + Lean `#check` of all 54 newly cited identifiers | 0 (`83` labels, `69` unique refs, `0` missing; all 54 checked) |
| Exact kernel replay (1-core) | `/usr/bin/time -v taskset -c 0 lake env lean CheckAll10.lean` | 0 (`773/773`, `55m43.68s`, `99%` CPU, `4.70 GiB` max RSS) |
| Replay negative control (1-core) | `taskset -c 0 lake env lean CheckMissing10.lean` | 1, as intended |

## X.11 CI

The workflow is "Lean Action CI" (`leanprover/lean-action@v1`), building the full repository default target `mathproofs:exe`:

| Head | Event | Run | Result | Created → updated (UTC) |
|---|---|---|---|---|
| `00df79948` | push | 49119498902 | **success** | 2026-12-13 14:08:13 → 15:37:55 |
| `00df79948` | pull_request | 49119503694 | **success** | 2026-12-13 14:08:15 → 15:34:26 |
| `ea0963d93` | pull_request | 49123249257 | **success** | 2026-12-13 14:44:05 → 14:47:05 |
| `f38b8773e` | pull_request | 49123511987 | **success** | 2026-12-13 14:46:37 → 14:59:15 |
| `6a1b9bdc1` | push | 49124019485 | **success** | 2026-12-13 14:51:34 → 16:11:31 |
| `6a1b9bdc1` | pull_request | 49124023355 | **success** (`20,476` jobs, `mathproofs:exe` built in `13m19s`) | 2026-12-13 14:51:36 → 15:04:59 |

The master-merge commit `adbf0924a` (PR #296, `0` diff lines in `DiameterFour/`) and this receipt commit follow in GitHub Actions.

## X.12 Paper

`preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.tex` (`129,006` bytes, sha256 `05dafb7512fb9efd9d20a7aecddc89d719e744348e2ba9ce902d4b582e4a33a8`) has been updated to match the exact tranche-9r Lean formalization:
- Adds Section `\ref{sec:s4039}` ("Single hub at orders 40 and 39, and parity at order 40 in M": Theorem `\ref{thm:s4039}` = `SingleHub40.false_of_40` / `SingleHub39.false_of_39`, Corollary `\ref{cor:s38m39}` = `card_le_38_of_single_hub` / `card_le_39_of_mixed`) and Section `\ref{sec:dd}` ("Ducoffe--Dumitru structural theory and Royle's theorem ($n\le 15$)": Theorem `\ref{thm:dd24}` = Sections 2–4 of `arXiv:2609.28594v1`, Theorem `\ref{thm:royle15}` = analytical `n ≤ 9` and unconditional Royle `n ≤ 15`, plus `DucoffeDumitruMin` and `IsReducedMinCounterexample`); extends Theorem `\ref{thm:residual}` with item (16); updates the abstract, Introduction, Table 1 (status), Table 2 (module map), and Section `\ref{sec:gap}` ("What is not proved") to state accurately what Lean proves and that `DucoffeDumitruMin 15 40` (`16 ≤ n ≤ 38` for S, `16 ≤ n ≤ 39` for M, `16 ≤ n ≤ 40` for T) is the sole remaining unformalized input.
- Structural checks passed: pure ASCII (`0` non-ASCII bytes), `2,328` lines, balanced braces and environments, `83` `\label`s, `69` unique `\ref`s, `3` `\cite`s, `0` missing references, and all `54` newly cited Lean identifiers verified by Lean `#check`.
- **PDF status:** `dominic` has no TeX or Tectonic installation and standing rules forbid fresh software installs without owner permission. Therefore `paper.pdf` was **not** regenerated on `dominic`; the committed `paper.pdf` remains the verified **24-page** Tectonic 0.17.0 build from `274d17a59` (through `SingleHub42`), `184,501` bytes, sha256 **`a21a8b3b98ff240220aa51cb9d4a0c1bae18e94461d22e35f049f716cbbfe382`**, pending Tectonic regeneration (`SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs --outdir <dir> paper.tex`) on a TeX-equipped host.
- **PDF addendum (tranche 10r Step 1, 2026-12-13 UTC):** The coordinator rebuilt `paper.pdf` on the desk TinyTeX toolchain directly from `paper.tex` (sha256 `05dafb7512fb9efd9d20a7aecddc89d719e744348e2ba9ce902d4b582e4a33a8`), yielding a **34-page** PDF (`505,115` bytes, sha256 **`d8497c16b62fa8edcaa92ffd1379ef1015c9677376d71fb3c5f5441271dd5d83`**, verified by `sha256sum` and `pdfinfo`). Committed to `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.pdf`, matching `paper.tex` exactly.

---

# Part XI — Tranche 10r, Section 5 and general orders through 26

**Verdict — PARTIAL.** The three full diameter-four statements remain conditional.
At the previous head `c169114826f1f69bb5ead4d85caccce05b2797d7` the common
small-order bound was 15. The unconditional Lean bound is now **26** for every
nonempty finite simple graph with minimum degree at least three. No diameter,
connectedness or hub restriction is required for this result. The separate
unconditional `C₄` or `C₈` bounds from Part X remain unchanged.

| Claim | Unconditional in Lean | Remaining minimal orders | Reduction |
|---|---|---|---|
| S, single hub | `n ≤ 26` or `n > 38` | 27–38 | `singleHubTheorem_of_ddMin26_38` |
| M, degrees four and five | `n ≤ 26` or `n > 39` | 27–39 | `mixedHubTheorem_of_ddMin26_39` |
| T, two degree-four hubs | `n ≤ 26` or `n > 40` | 27–40 | `twoDegreeFourTheorem_of_ddMin26_40` |

The sufficient input in the third column concerns **general** counterexamples
minimal in the pair (order, number of edges). The search also minimizes the
adjacency word among labellings of a fixed graph. These two uses of minimality
are distinct. `ducoffeDumitruMin_15_26` discharges the first eleven orders of
Part X's residual. `allThreeTheorems_of_ddMin26_40` takes `DucoffeDumitruMin 26 40`.
`allThreeTheorems_of_reduced26` makes the additional proved structural restrictions
available. No hub gap proposition or cubic order-48 result is required.

## XI.1 Paper and provenance

The coordinator supplied the TinyTeX build from the Part X source. Commit
`72e774a30214e3dd8be15ea30b15595350a70a4a` put the PDF, README, catalogue
entry and Part X addendum on both branches. The following checks were repeated
on the worktree in `preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/`.

| Command | Exit | Result |
|---|---:|---|
| `sha256sum paper.tex` | 0 | `05dafb7512fb9efd9d20a7aecddc89d719e744348e2ba9ce902d4b582e4a33a8` |
| `sha256sum /tmp/paper-140.pdf paper.pdf` | 0 | Both `d8497c16b62fa8edcaa92ffd1379ef1015c9677376d71fb3c5f5441271dd5d83` |
| `pdfinfo paper.pdf` | 0 | 34 pages, 505,115 bytes, pdfTeX 1.40.29 |

All three Lean Action CI runs at the paper commit completed successfully.
See the [PR run](https://github.com/derekblair/math-proofs/actions/runs/49134063719),
[feature push](https://github.com/derekblair/math-proofs/actions/runs/49134060435)
and [WIP push](https://github.com/derekblair/math-proofs/actions/runs/49134059918).
The matching TeX/PDF pair records the previous order-15 result. The stronger
order-26 and Section 5 results are in the [Lean proof map](lean/docs/erdos-gyarfas-diameter-four-hubs.md)
and [preprint README](preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/README.md).

## XI.2 Exactly what Section 5 establishes

All modules below are in [`DiameterFour/DucoffeDumitru`](lean/MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/).
The reference is [Ducoffe–Dumitru, §5, arXiv:2609.28594v1](https://arxiv.org/html/2609.28594v1#S5).

- **§5.1.** `Section5.lean` proves equivalence of the realizable forbidden lengths
  with absence of a dyadic cycle, the adjacency-word lexicographic order, and
  existence of a least representative. `sms_complete` allows any filter retaining
  every such representative, including a filter retaining inconclusive branches.
- **§5.2.** The nine graph constraints and all six predicates E₀–E₅ have relabelling
  invariance and the required structural implications. The CNF layer proves both
  directions of the sequential counters and cardinality encodings, and the
  two-colour encoding with one colour fixed. `Threshold.lean` composes counters
  with disjoint cells indexed by gate, row and column. `TableOne.lean` proves
  `e0_equisat`, `e1_equisat`, `e2_equisat` (for `n ≥ 3`) and `e4_equisat`.
  For the bound on the number of vertices with two high neighbours, all possible
  upper bounds on the high count are tested, including 0 and 1.
- **Search.** `Search.lean` proves `Closed.sound` and `closed_iff_noModel`.
  A refutation can split a Boolean variable, detect a clash or a falsified clause,
  exhibit a cycle among forced edges, or exhibit a permutation making the graph
  of all possible edges smaller than the forced graph. If neither propagator
  suffices, one may continue splitting. Completeness needs only the finitely many
  variables of the formula and edge projection. Colours and counters do not
  participate in the isomorphism test.
- **§5.3.** `theorem51_part1_of_sms26` requires E₀ zero-counts for 27–30 and
  E₁ or E₂ zero-counts for each of 31–40. `allThreeTheorems_of_tableOne`
  gives the equivalent route through finite search trees for those CNFs.
  `theorem51_part2_of_sms` and `theorem51_part3_of_sms` are conditional coverage
  implications for bipartite and cubic graphs. Their remaining counts are not
  needed for the hub claims.

The independent graph certificates establish `smsRefuted_E0_of_le_26`
and `TableOne.refutation_e0_of_le_26` for every positive order through 26.
The latter is an existence theorem. No execution of the authors' software,
printed zero-count, binary CNF format or particular solver trace is assumed
to be correct by Lean.

## XI.3 Kernel-checked graph searches

1. `Cert16.lean` extends the diameter-free checker with 16-cycle witnesses.
   `Orders17.lean` proves `hasDyadicCycle_of_le_17` from 129 degree-profile
   cases (7, 20, 51, 47 and 4 cases with 0 through 4 high vertices).
   There are 2,446,842 nodes in 83 shards and an assembly module.
   Section 5.3 cites Balaji [2] for the two general orders 16 and 17.
2. `Symmetric/State.lean`, `Checker.lean` and `Coverage.lean` provide a second
   route. In a minimal counterexample, the neighbours of a maximum-degree
   vertex are cubic. Excluding a square makes their internal edges a matching.
   With maximum degree `D` and matching size `t`, the radius-two pattern uses
   `1 + 3D − 2t` labels. Lean proves coverage of all 31 pairs satisfying
   `3 ≤ D`, `2t ≤ D` and `1 + 3D − 2t ≤ 26`.
3. Padding by isolated vertices gives one search for every order up to 26.
   The lower degree bound applies only to vertices incident to a present edge.
   A shortage leaf must witness such an edge. The symmetry rule proves a
   swap preserves the required, forbidden and saturated masks and degree caps.
   The negative branch can then exclude the whole interchangeable set after
   the positive representative has been refuted. Every proposed cycle is
   checked on explicit distinct vertices. Cuts match previously proved states.
4. The 574 shards plus `All.lean` contain 6,400 proofs with `decide +kernel`,
   including 31 roots. There are 363,018 branches, 70,869 saturation steps,
   363,049 shortage leaves and 4,311,375 cycle bans (694,125 squares,
   3,039,252 octagons, 577,998 cycles of length 16). The total is 5,108,311
   nodes plus 6,369 cut references.

Of the C++ sources, only the programme’s [certificate generators](research/eg-diameter-four-hubs/lean-certificate/)
were compiled or executed. The dossier replay programs were excluded.
The following commands ran from the generator directory with fresh output
directories on the workshop volume. Each command exited 0.

```sh
D=../../../lean/MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru
g++ -O2 -std=c++17 -Wall -Wextra certgen.cpp -o "$T/generator"
"$T/generator" U-DD17 "$T/regen"
diff -ru --exclude=Helpers.lean --exclude=Defs.lean --exclude=Case012.lean \
  --exclude=Case34.lean "$D/Orders17" "$T/regen"
g++ -O3 -std=c++17 -Wall -Wextra symmetric.cpp -o "$T/symmetric"
"$T/symmetric" 26 "$T/final26"
diff -ru "$D/Symmetric/Orders26" "$T/final26"
```

Both diffs were empty over 84 and 575 generated files respectively. SHA-256
is `375cf9c2f45a5ff9d9970599e3c9b5fc933334c6f649d2d80b29f2c47d2e4361`
for `certgen.cpp` and `9193b3ba0b4af1cf18532a383234e962c0a9a82e60060bc82968b70db554a132`
for `symmetric.cpp`.

## XI.4 Source integrity and scope

The proof head is `852e51ff77b51d392809b3c642818f9944b081cd`. The Git tree
`lean/MathProofs/ErdosGyarfas/DiameterFour` is
`57128e56e57381b7b035b62d7162eab4367eb8ce` and its sibling umbrella blob is
`9beb08418244acdbcc501b66cda953d458045722`. The feature branch integrated
`master` at `f0a66022fe9b7eec848bc0075aabe561c883d7dc` with both catalogue
entries and both import sets preserved. All Git commands used
`git -c core.hooksPath=/dev/null`.

- `git diff --exit-code c16911482..HEAD` on `Statements.lean`, `lean-toolchain`,
  `lakefile.lean`, `lake-manifest.json` and the dossier outside `lean-certificate/`
  exited 0. Source comparison also found all 83 earlier declaration blocks
  in `Residual.lean` and all seven in `DucoffeDumitru.lean` unchanged, including
  their proofs. `git diff --check` on the scoped Lean and generator changes exited 0.
- The two strict scans from §X.7 ran over all 1,446 scoped `.lean` files including
  the umbrella. Both returned 1 with no matches. A separate scan after removing
  comments found zero forbidden tokens (exit 0). There are 1,329 generated files.
- As a negative control on the symmetry checker, a preliminary order-25 root
  `(D,t) = (10,5)` passed (exit 0). Changing a shortage witness to the loop
  `(0,0)` made `decide +kernel` reject it (exit 1). These diagnostic files were
  kept outside the repository. The final data cover order 26 and subsume that
  earlier search.

```sh
d=lean/MathProofs/ErdosGyarfas/DiameterFour
grep -rnwE 'sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|partial|elab|syntax|run_cmd|initialize|debug' "$d" "$d.lean"
grep -rnE 'sorryAx|ofReduceBool|skipKernelTC|set_option|Lean\.Elab|Lean\.Meta|@\[' "$d" "$d.lean"
```

## XI.5 Fresh build with warnings as errors

The pinned toolchain was `leanprover/lean4:v4.35.0` (Lean commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). The mathlib dependency was
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The verification export on the
workshop volume started without a `.lake/build` tree. Only the pinned packages
were linked from the worktree. The shared build lock serialized both stages.
`df -h / .` and a check for at least 100 GiB free on root passed before each
build. Root had 114 GiB available.

While the first stage rebuilt the resumed sources, the new checker, search
calculus and certificate family were developed separately. The second stage
used the same fresh tree. It rebuilt precisely the 585 changed or added modules
including the umbrella and both affected reductions. The other 861 modules were
built from identical source blobs in the first stage. The sorted lists of
changed modules and the second stage's `Built` lines agreed exactly (diff exit 0).
The combined 1,446 names agree with both Git and the axiom audit (diff exit 0).

Commands below show the two exports from the repository root. `T` denotes the
verification directory. The strict Lake file differs only in the Lean flag
on the `MathProofs` library. No package settings in the repository changed.

```sh
git -c core.hooksPath=/dev/null archive 0473d28d3339baab44a164d60ddc7640bbaa2474 lean | tar -x -C "$T/fresh"
# In the exported lean/ directory, with the pinned .lake/packages link in place
sed '/^lean_lib MathProofs where$/a\  moreLeanArgs := #["-DwarningAsError=true"]' lakefile.lean > lakefile.strict.lean
/usr/bin/time -v lake -f lakefile.strict.lean build MathProofs.ErdosGyarfas.DiameterFour
# From the repository root, followed by the same build in the exported lean/ directory
git -c core.hooksPath=/dev/null archive 852e51ff77b51d392809b3c642818f9944b081cd lean | tar -x -C "$T/fresh"
/usr/bin/time -v lake -f lakefile.strict.lean build MathProofs.ErdosGyarfas.DiameterFour
```

| Stage | Exact exported blobs | Lake jobs | Wall time | Exit |
|---|---:|---:|---:|---:|
| Resumed sources, through 17 | 1,815/1,815 | 2,142 | 32m 11.47s | 0 |
| Final proof tree, through 26 | 2,416/2,416 | 2,724 | 31m 30.49s | 0 |

The blob check recomputed Git object hashes over the exported files against
`git ls-tree -r <commit> lean` (exit 0 twice). Each Lake log had 32 import-style
advisories about mathlib's module system. Lean produced no warnings or errors.
All 574 order-26 certificate shards, `All`, `Orders26`, `DucoffeDumitru`,
`Residual` and `DiameterFour` compiled.

## XI.6 Axiom audit

`lake -f lakefile.strict.lean env lean -j1 -DwarningAsError=true "$T/AxiomAudit11.lean"`
exited 0 in the final export. This local audit (SHA-256
`9cc82bce3f63c29567a6fdb11613946b89e8d0ef555e6333c7d3ba10d21fbbfc`)
imported the umbrella, enumerated every scoped module's `constNames` and ran
`Lean.collectAxioms` on each constant, rejecting unexpected axioms, direct
axiom declarations, opaque declarations and missing constants. It recorded zero
unsafe definitions and 11 compiler-generated definitions marked partial, all
with the suffix `._unsafe_rec`. They are generated recursion helpers. No scoped
source declares a partial definition.

```text
Modules 1446, constants 69517, theorems 50696, axiom union [Quot.sound, Classical.choice, propext], nonstandard 0
```

All 29 `#print axioms` commands gave the same list. Output, with
the common namespace `MathProofs.ErdosGyarfas.DiameterFour` omitted and line
wrapping normalized, follows.

```text
'radius_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'singleHub_four_or_eight_of_gt_38' depends on axioms: [propext, Classical.choice, Quot.sound]
'mixedHub_four_or_eight_of_gt_39' depends on axioms: [propext, Classical.choice, Quot.sound]
'twoDegreeFour_four_or_eight_of_gt_40_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.checkDD_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.hasDyadicCycle_of_le_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.Symmetric.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.Symmetric.Orders26.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.Symmetric.exclude_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.hasDyadicCycle_of_le_26' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.IsMinCounterexample.twentyseven_le_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.ducoffeDumitruMin_15_26' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.sms_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.Gate.equisat' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.TableOne.e0_equisat' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.TableOne.e1_equisat' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.TableOne.e2_equisat' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.TableOne.closed_iff_noModel' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.TableOne.refutation_e0_of_le_26' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.theorem51_part1_of_sms26' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.theorem51_part2_of_sms' depends on axioms: [propext, Classical.choice, Quot.sound]
'DucoffeDumitru.theorem51_part3_of_sms' depends on axioms: [propext, Classical.choice, Quot.sound]
'singleHubTheorem_of_ddMin26_38' depends on axioms: [propext, Classical.choice, Quot.sound]
'mixedHubTheorem_of_ddMin26_39' depends on axioms: [propext, Classical.choice, Quot.sound]
'twoDegreeFourTheorem_of_ddMin26_40' depends on axioms: [propext, Classical.choice, Quot.sound]
'allThreeTheorems_of_ddMin26_40' depends on axioms: [propext, Classical.choice, Quot.sound]
'allThreeTheorems_of_reduced26' depends on axioms: [propext, Classical.choice, Quot.sound]
'allThreeTheorems_of_sms26' depends on axioms: [propext, Classical.choice, Quot.sound]
'allThreeTheorems_of_tableOne' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## XI.7 Independent replay on one core

The local verification driver `Replay.lean` (SHA-256
`6c779a905addd6ba188e2dc406cb35cde86c00235084a9bb4da195c2f08c86d3`)
imported `LeanChecker` and called its `replayFromImports` sequentially
on exact module names, as in Appendix D. The first list excluded the three
parent modules that the final build replaced. The second list contained
those parents and all new modules. The first pass started as completed
modules became available in the fresh tree. A module was eligible only
after Lake wrote its trace. The second pass ran after the first finished.
Both used CPU 0.

```sh
# In the fresh lean/ directory, once for each of group1 and group2
export CHECK_LIST="$T/$group"
/usr/bin/time -v taskset -c 0 lake -f lakefile.strict.lean env lean -j1 "$T/Replay.lean"
# Compare the exact multisets of names
LC_ALL=C sort "$T/group1.ok" "$T/group2.ok" | diff -u "$T/all.txt" -
awk '/^Checked /{print $2}' "$T/audit.log" | LC_ALL=C sort | diff -u "$T/all.txt" -
```

| Pass | LeanChecker output | Wall time | Peak RSS (KiB) | Exit |
|---|---|---:|---:|---:|
| Identical modules | `Replayed 861 of 861 modules` | 1h 45m 36s | 5,055,360 | 0 |
| Added or rebuilt modules | `Replayed 585 of 585 modules` | 35m 31.35s | 3,525,748 | 0 |
| Combined replay list against the source list | 1,446/1,446, no differences | | | 0 |
| Axiom audit list against the source list | 1,446/1,446, no differences | | | 0 |

The negative control `taskset -c 0 lake -f lakefile.strict.lean env lean -j1 "$T/negative.lean"`
exited 1 as expected. `replayFromImports` rejected the missing object file for
`MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist`.

## XI.8 Integration and CI

The later `master` update `1e49bb4800d2efe1569c6ae631a5e3ba70af9b4e`
was integrated into the feature branch at `415b80606d2ccac89bec7bfbfa900feb1fc1f450`.
The designated-antichain and diameter-four entries and imports are both present.
`git diff --exit-code 852e51ff7 415b80606` on the scoped Lean tree and umbrella,
toolchain, Lake configuration, dependency manifest, paper source and PDF exited 0.
The re-export matched 2,438/2,438 blobs. The same strict Lake target completed
successfully (2,724 jobs, exit 0, 3.54s with the unchanged proof artifacts).

Section XI.1 records all three successful CI runs for the paper update. At
22:11 UTC on 2026-12-13, the [feature push](https://github.com/derekblair/math-proofs/actions/runs/49157396540)
for the final proof tree `852e51ff7` was running. The
[PR run](https://github.com/derekblair/math-proofs/actions/runs/49157401956)
and [WIP push](https://github.com/derekblair/math-proofs/actions/runs/49157396511)
were queued. The build, axiom and replay results above are local results for
the complete scoped tree. The three headline claims remain conditional on
the orders in the first table of Part XI.

---

# Part XII — Tranche 11r, all three diameter-four theorems

**Headline verdict — PASS.** Lean proves the three original propositions at
every order. None takes a general small-order exclusion, a solver result,
or a certificate as a hypothesis. The common assumptions are a finite
connected simple graph of diameter at most four, with every vertex other than the
listed hubs cubic. Triangles and adjacent hubs are allowed.

| Exceptional degrees | Theorem | Orders handled directly by the new diameter searches | Stronger conclusion of a four- or eight-cycle |
|---|---|---|---|
| S, one degree greater than three | `singleHubTheorem` | 34–38 after the general bound | `n > 38` |
| M, degrees four and five | `mixedHubTheorem` | All through 39 | `n > 39` |
| T, two vertices of degree four | `twoDegreeFourTheorem` | All through 40 | `n > 40` |

Each conclusion includes the existence of a cycle of power-of-two length.
The conjunction is `allThreeTheorems`. The stronger thresholds in the
last column are `singleHub_four_or_eight_of_gt_38`,
`mixedHub_four_or_eight_of_gt_39` and
`twoDegreeFour_four_or_eight_of_gt_40_all`. The original propositions
in `Statements.lean` retain their exact conclusions.

**General Ducoffe–Dumitru exclusion — PARTIAL.** The common bound rises
from 26 to 33. This closes orders 27, 28, 29, 30, 31, 32 and 33.
`DucoffeDumitru.hasDyadicCycle_of_le_33` applies to any nonempty finite
simple graph with minimum degree at least three. There is no diameter or
connectivity assumption. `IsMinCounterexample.thirtyfour_le_card` and
`DucoffeDumitru.ducoffeDumitruMin_15_33` give the exclusions under minimality.
The interval in `DucoffeDumitruMin lo hi` is `lo < n ≤ hi`. A proof of
`ducoffeDumitruMin_15_38` still needs **34–38**. The full first part
of Theorem 5.1 would also need 39 and 40. The direct diameter proofs
do not certify these general orders. For scale, a scratch general search
at 38 labels required 5,295,886 splits for maximum degree three alone
and hit a limit of 12,000,000 splits while still in the first degree-four
case. These pilot counts supply no Lean evidence.

## XII.1 What is excluded inside the remaining orders

At each order let `b` denote `DucoffeDumitru.degreeCutoff n`.
`IsMinCounterexample.maxDegree_lt_cutoff` forces maximum degree strictly
below `b`. The last column instead concerns the original graph in S.

| Order | b | Possible maximum degrees of a minimal counterexample, before other restrictions | Degrees passed to the direct proof of S |
|---|---:|---|---|
| 34 | 7 | 3–6 | 5 |
| 35 | 8 | 4–7 | 4, 6 |
| 36 | 8 | 3–7 | 5, 7 |
| 37 | 9 | 4–8 | 4, 6, 8 |
| 38 | 9 | 3–8 | 5, 7 |
| 39 | 10 | 4–9 | closed |
| 40 | 10 | 3–9 | closed |

A graph with minimum degree three and maximum degree three is cubic,
so handshaking excludes that degree at odd orders. In S the degree sum
`3(n − 1) + deg(h)` is even. `singleHub_of_degree_ge_nine` proves the
dyadic-cycle conclusion for every order at hub degree at least nine.
`singleHubTheorem_of_bounded33` uses the original profile, diameter bound,
exclusion of four- and eight-cycles, degree cutoff and parity. These leave
the 10 pairs in the last column. A minimal subgraph can lose the original
profile. The smaller list therefore belongs only to the direct proof of S.

## XII.2 Search and Section 5

Choose a maximum-degree vertex of degree `D`. Its neighbours are cubic
by minimality and independence of the high vertices, or directly by the
single-hub hypothesis. Excluding four-cycles makes the induced neighbourhood
a matching of size `t` with isolates and gives distinct exterior neighbours.
The labelled prefix uses `1 + 3D − 2t` vertices. A search at order `N`
allows isolates, bounds degrees by three on the root's neighbours and by
`D` elsewhere, and requires degree at least three at every incident vertex.
`Symmetric.CoveredFrom.mono` proves that padding by isolates transfers
coverage to smaller orders. `CoveredFrom.extend` attaches a new interval
of degrees to the coverage already proved for higher degrees.

| N | D searched | Feasible roots | Binary splits | Proofs including roots | Shards |
|---:|---:|---:|---:|---:|---:|
| 33 | 3–6 | 12 | 4,346,649 | 55,993 | 3,778 |
| 34 | 7 | 4 | 68,988 | 824 | 61 |
| 36 | 8 | 5 | 66,604 | 851 | 62 |
| 38 | 9 | 5 | 68,815 | 917 | 69 |
| 40 | ≥10 | 47 | 119,889 | 1,687 | 121 |
| **Total** | | **73** | **4,670,945** | **60,272** | **4,091** |

There are 50 feasible prefixes for 33 labels. The last four rows
above cover the 38 of these with `D ≥ 7`. The first row covers the rest.
`DucoffeDumitru.covered33` combines all five rows. It also gives the
31 earlier order-26 roots by padding.

Two extensions of the checker keep the data smaller.

- `Symmetric.exclude_permutation` allows a branch on `uv` to cover other
  choices `uw`. A product of swaps must fix `u`, send `v` to `w` and
  preserve present and absent edges, saturation and degree bounds. Both
  masks are symmetric. Checking the affected rows suffices. Pulling a
  putative completion back along the permutation contradicts the positive
  child. The permutation acts on the partial state.
- `Symmetric.packed_excludes` checks a simple prefix from `u` of length
  2, 6 or 14. Every neighbour of its last vertex outside the prefix is
  excluded as a neighbour of `u`, since the two further edges would close
  a cycle of length 4, 8 or 16. Invalid prefixes contribute the empty set.
  `Symmetric.finish_sound` checks that an incident vertex has at most
  two possible neighbours left. The prefix counts and labels use six
  bits each. The kernel computes the masks from the witnesses.

The independent source count found 4,522,772 `branch`, 148,173 `orbit`,
764,590 `close` and 4,671,018 `cover` nodes. This gives 10,106,553 nodes
excluding 60,199 references to separately proved states. The leaves equal
the splits plus the 73 roots. The three blocks encode 7,911,321,
35,544,406 and 12,801,319 prefixes respectively. For each family the root
names agree exactly with enumeration of `2t ≤ D` and `1 + 3D − 2t ≤ N`
in its degree range. Each assembly also proves coverage in Lean.

For every positive order through 33, `smsRefuted_E0_of_le_33`,
`smsRefuted_E1_of_le_33` and `smsRefuted_E2_of_le_33` use the filter
retaining all graphs. The three `TableOne.refutation_e*_of_le_33`
theorems give existence of closed searches (for E₂ from order three).
This covers all required E₀ rows and both E₁ and E₂ at 31–33. The proof uses
the graph certificates and the equivalences of Part XI.

Write `B` for `TableOne.below n`, the gate asserting that every degree
is below the cutoff. Both E₁ and E₂ enforce minimum degree three and
independence of the high vertices. Hence the maximum-degree argument
applies before minimizing. Through order 40, `TableOne.split_e1` and
`TableOne.split_e2` prove a refutation of `E ∧ ¬B` and equivalence of
refutability for `E ∧ B` and `E` (E₂ from order three). The extension to
the new gate may choose fresh auxiliary variables over the same graph.

`allThreeTheorems_of_boundedTableOne33` needs a closed search for
**either** capped encoding at each remaining order, chosen independently.
`allThreeTheorems_of_sms33` and `allThreeTheorems_of_tableOne33` accept
the corresponding uncapped evidence. `allThreeTheorems_of_bounded33`
uses the degree bound on reduced minimal counterexamples directly.

## XII.3 The diameter test and the three proofs

In `DucoffeDumitru.Symmetric.Hub`, `Local` requires a common point of
the two closed radius-two balls at any two nonisolated vertices. Take
a midpoint of a shortest path in the original graph. This condition
is invariant under relabelling and survives padding by isolates.
For a `far` leaf, `restrict_inv` removes impossible neighbours with path
witnesses. The remaining rows still contain every actual neighbour.
The checker takes their two-step closures with the centres included.
It verifies disjointness and an incident edge at each centre.
`distant_sound` proves the contradiction. `check_sound` uses this
test, the shortage test and the same symmetry argument as above.

### One hub

`SingleHub.lean` uses the general result through 33, the earlier
four- or eight-cycle theorem above 38 and the five new families below.
Label zero has a complete row. Every other nonisolated vertex is cubic.
For even hub degree the order is odd, so 37 labels suffice. For odd hub
degree we use 38. The labelled prefix at each degree is the same as
in §XII.2. `Covered.cycle` transfers each refutation to the original
graph. This proves `singleHubTheorem` via `singleHubTheorem_of_bounded33`.

### Two hubs

`TwoHubTheorems.lean` uses the diameter test on all graphs of the given
profiles up to 39 for M and 40 for T. Above these orders the stronger
cycle-length results apply. `Hub.PairCovered.cycle` gives labels 0 and
`N − 1` to the hubs of degrees `D` and four. Two distinct common
neighbours would force a square. Write `a` for adjacency and `c` for the
number of common neighbours. Both are in `{0,1}`. List the `c` common
neighbours, then the `D − a − c` private neighbours of the first hub and
the `4 − a − c` private neighbours of the second. Both hub rows are
complete. The cap parameter `N − 2` bounds every intermediate label by
three. Each of the eight roots is explicitly checked, including the
case of a triangle through both hubs. No general order-39 or order-40
result enters these arguments.

| Directory | Labels | Roots | Split nodes | Shortages | Distance tests | Proofs including roots | Shards |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Degree4` | 37 | 3 | 123,747 | 72,747 | 51,003 | 1,707 | 123 |
| `Degree5` | 38 | 3 | 370,144 | 256,151 | 113,996 | 5,331 | 366 |
| `Degree6` | 37 | 4 | 267,208 | 234,472 | 32,740 | 3,273 | 224 |
| `Degree7` | 38 | 4 | 60,489 | 45,719 | 14,774 | 845 | 63 |
| `Degree8` | 37 | 5 | 16,764 | 13,337 | 3,432 | 230 | 24 |
| `Pair4` | 40 | 4 | 1,583,354 | 755,012 | 828,346 | 22,392 | 1,471 |
| `Pair5` | 39 | 4 | 1,515,200 | 749,758 | 765,446 | 20,643 | 1,343 |

An independent count of the source terms found 2,075,553 nodes and
11,367 cut references in the five single-hub families. The two-hub
families have 7,704,292 nodes and 43,027 cut references. Counts exclude
the cut references from the nodes. In each family the number of
shortage and distance leaves is the number of splits plus the number
of roots. The separately proved statements number one per cut plus
one per root. The eight pair indices in the declarations agree with
the independent enumeration of `2a + c` for both degrees.

## XII.4 Source and regeneration

The resumed head was `76e8383722df1d3bb6f1087d383afca63bf0b4f2`. The first
integration `c7870f2612876d335fe21d20e94e8d8f80acb063` includes `master`
at `99a35a27571248e3ccaf5b97cd7a66b1d5fb9e48` (#153) with both sets of
catalogue entries and imports. The next two merges of `master` into the
feature branch were `2bd1cbb9e9145c812e9d1bd39f23f2719bd6a8ca` (#150 at
`4d8225c75e3daecab390c67541c1842af5ed523a`) and
`da446a27ac4f80b6f0d10135b82f9a2b84c10542` (#154 at
`210af353f3d165c5b15d45dde1bf2db48818f9df`). The next integration was
`322072ec83c96f74d9a87c3c09fa81fbd6d059a8` (#156 at
`9a576cbcf7cecf471158dbcfb8d35a0f90969c01`). The catalogue entries
and import sets were checked against both parents. At that integration
the totals were 226 nonblank catalogue lines and 64 imports. The proof commit
is `8705001250d061c58b99a4a15d4987b7d5f00e20`.
Its scoped directory is Git tree `00ef87164a72274060f0de87ae8a8300130511f1` and its
umbrella is blob `5b1b03adb1437bad274621f09f4cbf3a2f1432e2`.

The next integration `39207594a59a78cd2af545b877ae020bfca83745`
includes #160 (`7be66b0575e6512055defe10f092bc1644736999`) and #164
(`1b5b27b92b65a74729239bc75202a4b1fa0a23c7`). The same checks gave
228 nonblank catalogue lines and 66 imports. After #155
(`75e7916dae76cf5534cf122f1c22445a5cc22739`) and #166
(`17fa64c155a015b3d83be2738fa33bdbc5b71d82`) the integration
`ba2cf002ef29befef22a29189492934358ff511f` yielded 230 nonblank
catalogue lines and 68 imports. The scoped Lean tree,
umbrella, generator, toolchain, Lake configuration and dependency
manifest matched the proof commit exactly. Git hooks were disabled
throughout.

The pin, Lake configuration and manifest, `Statements.lean` and the
dossier outside `lean-certificate/` are unchanged from the resumed head.
The 95 previous declaration blocks in `Residual.lean` and the 17 in
`DucoffeDumitru.lean` were present verbatim, including proofs. The scoped
`git diff --no-renames --check` passed. The two raw scans in §XI.4 both
returned 1 with empty output. The scan after stripping comments also found
zero forbidden tokens. This covers 8,600 scoped Lean files including the
umbrella, of which 8,471 are generated.

The untrusted generator `lean-certificate/symmetric.cpp` has SHA-256
`e884b5a4d9a2a23cb41ed8afd118c129fc2b618e37fd80fca65b4d887688964b`.
The [regeneration commands](research/eg-diameter-four-hubs/lean-certificate/README.md#rooted-searches-through-33-and-high-maximum-degrees-through-40)
use weight 3,400 for the general families and 3,200 for the seven diameter
families. Recursive byte comparisons passed on all twelve directories,
including the assembly modules. At weight 3,000 the compatibility mode reproduced all 575
previous order-26 files. The branch replaces those 574 shards with the
restriction of the order-33 result, keeping all 31 root statements and
`Orders26.covered` in `Orders26/All.lean`. No dossier script was executed.

### Negative controls

For the order-33 degree-three piece `piece4` in `Certs000.lean`,
the unchanged declaration succeeded. Dropping the packed path witnesses
and substituting the identity for a nontrivial permutation each
independently produced exit 1 at the `decide` proof. For `Degree8`,
`Certs000.lean`, the single-hub `piece0` with 15 distance tests passed.
Replacing the second centre and its witness by the first pair, or
deleting the distance exclusions, each gave exit 1 at `decide`.
All controls ran on scratch copies.

## XII.5 Fresh strict build

The pinned Lean version is 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib is at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The work used the build
volume and the shared `flock /tmp/dominic-lean-build.lock`. Before
each build, `df` had to show more than 100 GiB free on the root volume.

The following reproduces the final check in one export. `T` is a fresh
scratch directory, `PACKAGES` an absolute path to the pinned dependency
cache. No project build artifacts are needed.

```sh
set -eu
df -h / "$T"
test "$(df --output=avail -B1 / | tail -1)" -gt 107374182400
git -c core.hooksPath=/dev/null archive ba2cf002ef29befef22a29189492934358ff511f lean | tar -x -C "$T"
cd "$T/lean"
mkdir -p .lake "$T/tmp"
export TMPDIR="$T/tmp"
ln -s "$PACKAGES" .lake/packages
sed '/^lean_lib MathProofs where$/a\  moreLeanArgs := #["-DwarningAsError=true"]' lakefile.lean > lakefile.strict.lean
flock /tmp/dominic-lean-build.lock /usr/bin/time -v lake -f lakefile.strict.lean build MathProofs.ErdosGyarfas.DiameterFour
```

The recorded run was staged, starting with no project oleans.
A prior attempt at stage 3 on `39207594a` ended with signal 15 after
180 modules with no logged Lean error. I set the entire interrupted
export aside. The recorded stage 3 began again with a new export and
a new copy of the stage 2 artifacts. It reused no results from the
interrupted attempt. The strict
Lake file had SHA-256
`38e22c7031a4cf368d6b4a8d0be35f4fde61b5126549a4e69878acd2c8262631`.
Stage 0 compiled the existing dependencies of the older order bounds,
the chart cases, `Orders17`, `Search`, `Symmetric.Checker` and
`Symmetric.Coverage`. Stage 1 built the umbrella and `Symmetric.Hub.Coverage`.
Stage 2 built the umbrella and `Symmetric.Hub.Pair`. Stage 3 built
the umbrella, which now imports all the proofs.

| Stage | Git commit | Lake jobs | Scoped modules compiled | Wall time | Peak RSS in KiB | Exit |
|---|---|---:|---:|---:|---:|---:|
| 0 | `c7870f261` | 2,145 | 867 | 30:28.64 | 4,800,112 | 0 |
| 1 | `803fca447` | 3,857 | 1,714 | 42:26.55 | 3,481,320 | 0 |
| 2 | `d61af4886` | 4,664 | 808 | 28:14.84 | 3,838,932 | 0 |
| 3 | `ba2cf002e` | 9,878 | 6,605 | 3:27:36 | 6,951,780 | 0 |

The intermediate order-31 search was replaced by the order-33 family
at `e369bfab2af373017e13b04009f498552d0992d7`. For the final export
each source blob was hashed as a Git blob and compared with `git ls-tree`
(9,951 matches). The only project artifacts carried forward came from
these strict builds. All files for retired and affected modules were
moved out of the copied build directory before the last build. The
1,995 retained oleans and their Lake traces were byte-compared with
the previous stage. No changed source was in that set. The remaining
6,605 modules had no pre-existing trace. Their names exactly matched
the final Lake log's list of compilations. The union of the retained
modules and these compilations is the complete final source list.
Each log contains 32 Lake advisories about importing Mathlib modules
designed for the module system. There were no other warnings. The
project modules compiled with `-DwarningAsError=true` throughout.

## XII.6 Axiom audit

A separate file imported the final umbrella and Lean. The command
`lake -f lakefile.strict.lean env lean -j1 -DwarningAsError=true "$T/FinalT.lean"`
exited 0. The file's SHA-256 was
`8728781d0dd58f6a473c887cebaa1ea7eff34ba6a0525c66bc0b6480c9eda17a`. It used `#print axioms`
on the named results and the complete constant check of §XI.6. It rejected
any scoped axiom or opaque declaration and any dependency outside the
three standard axioms. Module lists were compared with the source tree
as exact multisets.

| Stage | Scoped modules | Constants | Theorems | Nonstandard axioms |
|---|---:|---:|---:|---:|
| General bound through 31 | 2,579 | 124,209 | 87,186 | 0 |
| Single hub with the intermediate bound | 3,386 | 158,490 | 110,074 | 0 |
| Final umbrella | 8,600 | 394,802 | 267,614 | 0 |

For `singleHubTheorem`, `twoDegreeFourTheorem`, `mixedHubTheorem`,
`allThreeTheorems`, `hasDyadicCycle_of_le_33` and
`ducoffeDumitruMin_15_33`, the dependency list is
`[propext, Classical.choice, Quot.sound]`. The union across every scoped
constant is the same set. All 89 `#print axioms` results agreed. The sweep
found no unsafe definitions and 11 compiler-generated partial helpers,
all ending in `._unsafe_rec`. No scoped source declares a partial definition.
The final audit took 0:11.36 with peak RSS 7,339,256 KiB.

## XII.7 Kernel replay

The driver from §XI.7, SHA-256
`6c779a905addd6ba188e2dc406cb35cde86c00235084a9bb4da195c2f08c86d3`,
called `LeanChecker.replayFromImports` sequentially. The command below
was pinned to CPU 0. Each input list used the exact qualified names.
A module became eligible only after its Lake trace appeared.

```sh
export CHECK_LIST="$T/$group"
/usr/bin/time -v taskset -c 0 lake -f lakefile.strict.lean env lean -j1 "$T/Replay.lean"
```

| Pass | Modules replayed | Wall time | Peak RSS in KiB | Exit |
|---|---:|---:|---:|---:|
| 1 | 865 of 865 | 2:24:56 | 5,081,508 | 0 |
| 2 | 1,714 of 1,714 | 2:50:08 | 4,921,388 | 0 |
| 3 | 808 of 808 | 1:40:50 | 4,571,392 | 0 |
| 4 | 6,605 of 6,605 | 12:49:25 | 7,995,272 | 0 |

The exits above are for the timed Lean commands. After the first
one finished, an edited shell wrapper tried to compare files for
pass 4 before they existed. That comparison returned 2. An explicit
comparison of sorted `group1.ok` against `group1.txt` then returned
0 with no differences. The first two passes together matched the
2,579 source modules of stage 1, and the next comparison matched
3,386 at stage 2.

For the final comparison, take the first two lists without the obsolete
umbrella, then the third list including its new umbrella. Remove all
superseded modules and add the last list. The following comparisons
exited 0, with no output. No duplicates were discarded.

```sh
export LC_ALL=C
(sort group1.ok group2.ok | grep -vx MathProofs.ErdosGyarfas.DiameterFour; cat group3.ok) | sort > prior-ok.txt
comm -23 prior-ok.txt superseded.txt | diff -u retained.txt -
sort retained.txt group4.ok | diff -u allT.txt -
awk '/^Checked /{print $2}' auditT.log | sort | diff -u allT.txt -
awk '/Built MathProofs/{print $4}' build3.log | sort | diff -u group4.txt -
```

The negative control called the same pinned `replayFromImports` function on
`MathProofs.ErdosGyarfas.DiameterFour.DoesNotExist`. It exited 1 with
the missing-object error. The final inventory contains 8,600
modules, each with a successful build, axiom audit and replay.

<details>
<summary>Reproduce the independent audit and replay on the final tree</summary>

Save the two snippets as `FinalT.lean` and `Replay.lean` in the scratch
directory `T`. They run outside the project. To check the final source
in a single pass from `$T/lean`, use the audit command in §XII.6 and
prepare an unused list path for the replay command in §XII.7.

```sh
d=MathProofs/ErdosGyarfas/DiameterFour
group=complete
find "$d" "$d.lean" -name '*.lean' | sed 's/\.lean$//;s@/@.@g' | LC_ALL=C sort > "$T/$group.txt"
test ! -e "$T/$group.ok"
```

```lean
import MathProofs.ErdosGyarfas.DiameterFour
import Lean

open Lean Elab Command
open MathProofs.ErdosGyarfas.DiameterFour
open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

#print axioms radius_three
#print axioms singleHub_four_or_eight_of_gt_38
#print axioms mixedHub_four_or_eight_of_gt_39
#print axioms twoDegreeFour_four_or_eight_of_gt_40_all
#print axioms checkDD_sound
#print axioms hasDyadicCycle_of_le_17
#print axioms Symmetric.check_sound
#print axioms Symmetric.Orders26.covered
#print axioms Symmetric.exclude_minimal
#print axioms hasDyadicCycle_of_le_26
#print axioms IsMinCounterexample.twentyseven_le_card
#print axioms ducoffeDumitruMin_15_26
#print axioms sms_complete
#print axioms Gate.equisat
#print axioms TableOne.e0_equisat
#print axioms TableOne.e1_equisat
#print axioms TableOne.e2_equisat
#print axioms TableOne.closed_iff_noModel
#print axioms TableOne.refutation_e0_of_le_26
#print axioms theorem51_part1_of_sms26
#print axioms theorem51_part2_of_sms
#print axioms theorem51_part3_of_sms
#print axioms singleHubTheorem_of_ddMin26_38
#print axioms mixedHubTheorem_of_ddMin26_39
#print axioms twoDegreeFourTheorem_of_ddMin26_40
#print axioms allThreeTheorems_of_ddMin26_40
#print axioms allThreeTheorems_of_reduced26
#print axioms allThreeTheorems_of_sms26
#print axioms allThreeTheorems_of_tableOne
#print axioms Symmetric.packed_excludes
#print axioms Symmetric.finish_sound
#print axioms Symmetric.exclude_permutation
#print axioms Symmetric.CoveredFrom.mono
#print axioms Symmetric.CoveredFrom.extend
#print axioms Symmetric.CoveredFrom.cycle
#print axioms Symmetric.CoveredFrom.maxDegree_lt
#print axioms Symmetric.Orders33.covered
#print axioms Symmetric.Orders34.covered
#print axioms Symmetric.Orders36.covered
#print axioms Symmetric.Orders38.covered
#print axioms Symmetric.Orders40.covered
#print axioms hasDyadicCycle_of_le_33
#print axioms IsMinCounterexample.thirtyfour_le_card
#print axioms ducoffeDumitruMin_15_33
#print axioms smsRefuted_E0_of_le_33
#print axioms smsRefuted_E1_of_le_33
#print axioms smsRefuted_E2_of_le_33
#print axioms TableOne.refutation_e0_of_le_33
#print axioms TableOne.refutation_e1_of_le_33
#print axioms TableOne.refutation_e2_of_le_33
#print axioms covered_of_le_40
#print axioms IsMinCounterexample.maxDegree_lt_cutoff
#print axioms hasDyadicCycle_of_large_hub
#print axioms TableOne.below_of_avoids
#print axioms TableOne.split_e1
#print axioms TableOne.split_e2
#print axioms theorem51_part1_of_sms33
#print axioms ducoffeDumitruMin_33_of_sms
#print axioms ducoffeDumitruMin_33_of_bounded
#print axioms ducoffeDumitruMin_33_of_tableOne
#print axioms singleHubTheorem_of_ddMin33_38
#print axioms mixedHubTheorem_of_ddMin33_39
#print axioms twoDegreeFourTheorem_of_ddMin33_40
#print axioms allThreeTheorems_of_ddMin33_40
#print axioms allThreeTheorems_of_bounded33
#print axioms allThreeTheorems_of_sms33
#print axioms allThreeTheorems_of_tableOne33
#print axioms allThreeTheorems_of_boundedTableOne33
#print axioms singleHub_of_degree_ge_nine
#print axioms singleHubTheorem_of_bounded33
#print axioms Symmetric.exclude_permutation_of_iso
#print axioms Symmetric.orbit_spec_of_iso
#print axioms Symmetric.Hub.restrict_inv
#print axioms Symmetric.Hub.distant_sound
#print axioms Symmetric.Hub.check_sound
#print axioms Symmetric.Hub.Covered.cycle
#print axioms Symmetric.Hub.Degree4.covered
#print axioms Symmetric.Hub.Degree5.covered
#print axioms Symmetric.Hub.Degree6.covered
#print axioms Symmetric.Hub.Degree7.covered
#print axioms Symmetric.Hub.Degree8.covered
#print axioms singleHubTheorem
#print axioms covered33
#print axioms Symmetric.Hub.PairCovered.cycle
#print axioms Symmetric.Hub.Pair4.covered
#print axioms Symmetric.Hub.Pair5.covered
#print axioms twoDegreeFourTheorem
#print axioms mixedHubTheorem
#print axioms allThreeTheorems

run_cmd do
  let env ← getEnv
  let scope := `MathProofs.ErdosGyarfas.DiameterFour
  let mods := env.header.moduleNames.filter (fun m => scope.isPrefixOf m)
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut union : NameSet := {}
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no module {m}"
    let names := env.header.moduleData[i.toNat]!.constNames
    for c in names do
      let some ci := env.find? c | throwError "missing constant {c}"
      match ci with
      | .axiomInfo _ | .opaqueInfo _ => throwError "axiom or opaque {c}"
      | .defnInfo d =>
        if d.safety == .unsafe then logInfo m!"unsafe definition {c}"
        if d.safety == .partial then logInfo m!"partial definition {c}"
      | .thmInfo _ => thms := thms + 1
      | _ => pure ()
      for a in (← Lean.collectAxioms c) do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unexpected axiom {a} in {c}"
        union := union.insert a
    total := total + names.size
    logInfo m!"Checked {m} ({names.size})"
  logInfo m!"Modules {mods.size}, constants {total}, theorems {thms}, axiom union {union.toList}, nonstandard 0"
```

```lean
import LeanChecker
open Lean

unsafe def verifyReady : IO Unit := do
  initSearchPath (← findSysroot)
  let some base ← IO.getEnv "CHECK_LIST" | throw (IO.userError "missing CHECK_LIST")
  let names := (← IO.FS.readFile (base ++ ".txt")).splitOn "\n" |>.filter (· != "")
  let mut pending := names
  let mut count := 0
  let mut stale := 0
  while !pending.isEmpty do
    let mut later := []
    for s in pending do
      let name := s.toName
      let trace : System.FilePath := ".lake/build/lib/lean/" ++ (s.replace "." "/") ++ ".trace"
      if ← trace.pathExists then
        replayFromImports name
        IO.FS.withFile (base ++ ".ok") .append fun out => out.putStrLn s
        count := count + 1
      else
        later := s :: later
    if pending.length == later.length then
      stale := stale + 1
      if stale ≥ 90 then throw (IO.userError s!"waiting on {later.length} modules")
      IO.sleep 20000
    else
      stale := 0
    pending := later.reverse
  IO.println s!"Replayed {count} of {names.length} modules"

#eval verifyReady
```

</details>

## XII.8 Paper

[Source](preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.tex)
and [PDF](preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.pdf).
Sections 22, 24 and 25 explain the order-33 bound and the two types of
diameter search. Section 27 separates the remaining general exclusions.

| Artifact | SHA-256 |
|---|---|
| `paper.tex` | `455ea8e8e90599f6068df9148dac88331e06d1eff3537cd0513af417cbec2f77` |
| `paper.pdf` (36 pages, 461,363 bytes) | `d0d612b111f4276489e8fcafb251cccee67671594e1a0e56550782c730f6afac` |

The local TeX installation lacked the LaTeX format. The build used the
existing offline `alexgshaw/overfull-hbox:20251031` image, ID
`sha256:67fe0ccc0ff2305d6fcb3652977d377b901bb7bd96904b6765835935574992e1`.
This uses pdfTeX 1.40.25, the Computer Modern fallback and standard
table rules. Each of two fresh directories contained only a copy
of the source before the following command ran, under the shared lock.

```sh
docker run --pull=never --rm --network=none --cap-drop=ALL \
  -v "$PWD:/work" -w /work -e SOURCE_DATE_EPOCH=1797120000 \
  alexgshaw/overfull-hbox:20251031 sh -ec '
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex >pass$pass.txt
  done'
```

The third passes reported 19 underfull boxes each, no overfull boxes
and no LaTeX warnings. The two PDFs and the checked-in PDF agreed
byte for byte. Both input copies matched the checked-in TeX.

## XII.9 GitHub Actions

The three runs for the resumed head `76e8383722df1d3bb6f1087d383afca63bf0b4f2`
finished as follows on 14 December 2026. Times are UTC.

| Event | Result | Finished |
|---|---|---|
| [Feature push](https://github.com/derekblair/math-proofs/actions/runs/49170866672) | Success | 03:03 |
| [WIP push](https://github.com/derekblair/math-proofs/actions/runs/49170866799) | Success | 05:13 |
| [Pull request](https://github.com/derekblair/math-proofs/actions/runs/49170875445) | Cancelled at the six-hour limit | 06:20 |

The [PR job](https://github.com/derekblair/math-proofs/actions/runs/49170875445/job/151261138594)
ran from 00:19:45 to 06:20:02. Its check annotation gives the reason
`The job has exceeded the maximum execution time of 6h0m0s`.
At 19:17 UTC the [feature push](https://github.com/derekblair/math-proofs/actions/runs/49226425087),
[WIP push](https://github.com/derekblair/math-proofs/actions/runs/49226425047)
and [PR run](https://github.com/derekblair/math-proofs/actions/runs/49226443689)
for the strict build commit `ba2cf002e` were in progress. The verdict
above uses local checks of the complete diameter-four formalization on
the pinned toolchain.

## XII.10 Subsequent integrations

After #157 (`da5b02b57332d8bb6ef0ba17f49e68acb5c378a1`) the integration
`ab0a37a1365f8633bca4150fbe9c1f132a81ece0` gave 231 nonblank catalogue
lines and 68 imports. The scoped Lean files, generator and build inputs
matched the strict build commit byte for byte.

# Part XIII — Tranche 12, general graphs through order 38

**PASS for all three headlines and the general bound through 38.**
The [final build and axiom audit](#xiii7-completion-on-bakkie-15-december-2026) cover the full umbrella.

The extension covers **all five orders 34–38**.
For every nonempty finite simple graph of minimum degree at least
three on at most 38 vertices, Lean proves the existence of a cycle
whose length is a power of two. There is no connectivity, diameter,
parity or degree-profile assumption. The three diameter-four results
continue to hold at every order.

The initial tranche 12 proof revision was `3d7a042994939d8bbf6ba016d4800ffb076dfe76`.
The scoped directory is Git tree `3163b11f368ada30a4085d54e5233fd43bd17922`.
The previous draft head was `4f262d171077784a9e3c2c6a802c25b61c683a0e`.
`Statements.lean`, `lean-toolchain`, `lakefile.lean` and the manifest
were unchanged at that revision. The dossier is unchanged outside the certificate directory.

## XIII.1 Result and remaining general cases

[Orders38.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Orders38.lean)
proves `DucoffeDumitru.hasDyadicCycle_of_le_38` and
`IsMinCounterexample.thirtynine_le_card`. In
[DucoffeDumitru.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru.lean),
`ducoffeDumitruMin_15_38` excludes the full interval `(15,38]`,
and `ducoffeDumitruMin_33_38` isolates this tranche. The graph
theorem gives the semantic SMS zero counts and the corresponding
Table 1 search refutations for E₀ and E₁ on 1–38 and E₂ on 3–38.
For the semantic search we can retain every graph. The equivalences
in `Search.lean` then give existence of a closed search. No external
solver run or reported zero count enters the proof.

For Ducoffe–Dumitru Theorem 5.1(1) **general orders 39 and 40 remain
conditional**. Each minimal counterexample would have maximum degree
at most nine. The following sufficient hypotheses refer to those
two orders alone.

| Result in `DucoffeDumitru` | Hypothesis |
|---|---|
| `ducoffeDumitruOrder40_of_min38` | `DucoffeDumitruMin 38 40` |
| `theorem51_part1_of_bounded38` | No reduced minimal counterexample with maximum degree at most nine |
| `theorem51_part1_of_sms38` | Semantic zero count for either E₁ or E₂ at each order |
| `theorem51_part1_of_tableOne38` | Closed Table 1 search for either encoding at each order |
| `theorem51_part1_of_boundedTableOne38` | Same choice with the strict cap `degree < 10` |

[SingleHub.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/SingleHub.lean)
now applies `singleHubTheorem_of_ddMin38` to the proved interval.
The two-hub searches at orders 39 and 40 apply only to the indicated
profiles of diameter at most four. They do not close either general
order.

## XIII.2 Coverage and checked computation

Choose a counterexample minimizing first order and then size. Vertices
of degree at least four are independent. At any such vertex of degree
`D` the neighbours are cubic. The absence of a square makes the edges
among them a matching of size `t` and forces distinct neighbours
outside the closed neighbourhood. This pattern uses `1 + 3D − 2t`
vertices. Padding with isolates preserves the lower bound on incident
vertices. The two maximum-degree families exclude degrees at least ten
through order 40 and degree nine through order 38.

1. If a high vertex is on a triangle, choose it as centre. The degree is
   between four and eight and `1 ≤ t ≤ D/2`. Seal its entire row. The
   chosen centre need not maximize the degree. The fourteen searches
   impose no upper degree bound elsewhere, using independence of high
   vertices to close rows locally.
2. Every remaining triangle is entirely cubic. Start with a triangle
   and enforce this fact whenever a triangle occurs among the recorded
   edges. Four neighbours at a triangle vertex close the branch.
3. With triangles gone, consider cycles of lengths five, six and seven
   in turn. Each is labelled in cyclic order. Every shorter length has
   either been excluded or is dyadic. After length seven, choose any
   edge and use the absence of cycles of lengths three through eight.
4. [Coverage.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Symmetric/Girth/Coverage.lean)
   proves the case split. `Cases.cycle` passes from minimal
   counterexamples to arbitrary graphs. `Cases.incident` restricts a
   padded completion with a recorded edge to its nonempty support.
   This recovers the old star statements without duplicate searches.
   The 21 earlier general roots at 33, 34 and 36 and 19 single-hub
   roots at degrees four through eight retain their conclusions.
   The 31 order-26 roots still follow by restriction.

[Rules.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Symmetric/Girth/Rules.lean)
and [Checker.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Symmetric/Girth/Checker.lean)
prove the semantics and soundness of the tree checker. Each split
tries a pair. Certified permutations allow its negative branch to
exclude interchangeable choices. A cut requires equality of both pair
masks and the set of saturated vertices. A shortage leaf gives an
incident vertex and proves at most two neighbours possible. A prefix
of length `k` excludes endpoints that would close a cycle of length
`k + 2` when this length is 4, 8 or 16, or below the current girth
bound. The case `g = 3` alone allows the cubic-triangle rules.

| Directory | Labels | Roots | Split nodes | Proofs including roots | Shards |
|---|---:|---:|---:|---:|---:|
| `Orders40` | 40 | 47 | 119,889 | 1,687 | 121 |
| `Orders38` | 38 | 5 | 68,815 | 917 | 69 |
| `High4` | 38 | 2 | 5,846,231 | 119,086 | 8,007 |
| `High5` | 38 | 2 | 1,833,926 | 33,986 | 2,295 |
| `High6` | 38 | 3 | 732,138 | 12,574 | 854 |
| `High7` | 38 | 3 | 265,288 | 4,315 | 296 |
| `High8` | 38 | 4 | 125,345 | 1,946 | 137 |
| `Case3` | 38 | 1 | 5,572,013 | 103,858 | 7,064 |
| `Case5` | 38 | 1 | 420,217 | 8,728 | 622 |
| `Case6` | 38 | 1 | 97,093 | 1,899 | 144 |
| `Case7` | 38 | 1 | 475 | 8 | 4 |
| `Case9` | 38 | 1 | 36 | 1 | 1 |
| Total | | 71 | 15,081,466 | 289,005 | 19,614 |

The ten new families contain 6,216,827 single-pair splits and 8,675,935
splits with alternatives. The leaves consist of 14,389,850 shortages
and 502,931 contradictions at triangle vertices, with 286,382 exact
references to earlier proofs. These counts come from the Lean terms.
For each family the number of terminal leaves equals splits plus
roots. Proofs including roots equal references plus roots. The
shard counts exclude `All.lean`.

The untrusted generator
[`symmetric.cpp`](research/eg-diameter-four-hubs/lean-certificate/symmetric.cpp)
has SHA-256 `2dc5e3975fadc63f34e95e17af4c4b5a7119f0474be3c291f8c5760d3782b30f`. The generation commands are in the
[certificate notes](research/eg-diameter-four-hubs/lean-certificate/README.md#general-graphs-through-38-and-the-maximum-degree-bound-at-39-and-40).
After correcting the generator's count of orbit nodes to exclude plain
`pick` decisions, I compiled it from a scratch copy with GCC in C++17
mode (`-O3 -Wall -Wextra`). I regenerated the twelve general families
and both two-hub families in empty directories. All fourteen recursive
comparisons with the committed files were byte-identical. Lean checks
the output independently by `decide +kernel`.

## XIII.3 Initial strict Lean build on dominic

The build used Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Only the
pinned package cache was linked into the fresh export. There were no
project oleans at the start. Every build used the shared lock and
checked the 100 GiB free-space floor on the root volume. The strict
Lake configuration was a scratch copy. To reproduce in one pass, set
`T` to a new directory on the build volume and `PACKAGES` to the
absolute path of the pinned dependency cache.

```sh
set -eu
df -h / "$T"
test "$(df --output=avail -B1 / | tail -1)" -gt 107374182400
git -c core.hooksPath=/dev/null archive 3d7a042994939d8bbf6ba016d4800ffb076dfe76 lean | tar -x -C "$T"
cd "$T/lean"
mkdir -p .lake "$T/tmp"
export TMPDIR="$T/tmp"
ln -s "$PACKAGES" .lake/packages
sed '/^lean_lib MathProofs where$/a\  moreLeanArgs := #["-DwarningAsError=true"]' lakefile.lean > lakefile.strict.lean
flock /tmp/dominic-lean-build.lock /usr/bin/time -v lake -f lakefile.strict.lean build MathProofs.ErdosGyarfas.DiameterFour
```

The base stage and batch 1-0 passed the strict build, a total of 2,278 modules. The latter includes the checker, the coverage proof, the two maximum-degree families and six of the ten new certificate families. The continuation on bakkie rebuilt these from source along with every larger batch (§XIII.7).

## XIII.4 Source and axioms

The two source scans in Part XII found zero matches on this revision as well. The final umbrella axiom check passed (§XIII.7).

## XIII.5 Paper

[TeX source](preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.tex) and [PDF](preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.pdf).
The general bound and the certificate table appear in Section 22.
Sections 24 and 25 handle the three profiles. Section 27 records
the open general cases.

| File | SHA-256 |
|---|---|
| `paper.tex` | `599eba6e8c66d87aaec421939ba2cca95d2392099c4936646a94f3958e7679aa` |
| `paper.pdf` (36 pages, 462,700 bytes) | `f703896eb243e11d703d33a9cb99aba57a7058c4194f50f58b6834cd806a9b1f` |

I used the same local offline image and the three-pass pdfLaTeX
command in §XII.8, with `SOURCE_DATE_EPOCH=1797120000`, shell
escape disabled, and two new directories each containing only
`paper.tex`. Each last pass gave 23 underfull boxes, zero overfull
boxes and zero warnings. The two PDFs agree byte for byte with each
other and with the committed PDF. Both input copies match the
committed TeX.

## XIII.6 Integration

Before proof work, `f88762b1a145fa7ab9271f1c52e3a19d327b4ae9`
integrated `379cd50b7e949009bb884ae26d104fb4b3dbe52b` after #170.
`e47f2ba459b2ea114b07b46e70f3cdc8c7d4e990` then integrated
`0ed875e0c1b436de2e45bfc1cbfd3cdf2660da78` after #169.
The nonblank catalogue entries and Lean imports were checked against
the parent unions, with 234 and 68 entries respectively at the first
integration and 235 and 70 at the second.

The integration `f05cd3b0fd4373459507b2d40f9b4262cba8752f` includes
#149 (`dca1c414e3e7adb52a3b0f8c01545fb946b3d731`) and #167
(`324d25f28ac9f7a1459ec0a558a6fd69b65c8106`). The checks gave 242
nonblank catalogue entries and 75 imports. All scoped Lean files,
the generator, pin and manifest matched the proof revision. The
paper matched `905a5c6024514f9c7da7cab808478a53989c7522`.

Git hooks were disabled. The PR remains a draft. The coordinator
requested local verification and the manuscript PDF as the gate,
so this receipt makes no claim about the GitHub Actions queue.

## XIII.7 Completion on bakkie, 15 December 2026

The resumed branch was `ef6d2369f31f9f559b5c305e778868db81c4e988`.
The proof additions are at `a58d7fd2251be3ab365111f403056ac70e937bc7`,
with directory tree `32c9e4f51a37641fd64dd448f3aa70d130ad28ab` and umbrella
blob `c23c80373b4ea54f0ecb6d35605f347027cc41a3`.

### Headline and statement check

[SingleHub.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/SingleHub.lean)
uses the general exclusion through 38 and the four- or eight-cycle result above 38.
[TwoHubTheorems.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/TwoHubTheorems.lean)
uses `Pair5.covered.cycle` through 39 and `Pair4.covered.cycle` through 40,
then the corresponding four- or eight-cycle results. The joint conclusion is

```lean
theorem allThreeTheorems :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u}
```

It takes no external hypothesis. All three propositions and the definitions of
`DiamLE`, `HasDyadicCycle` and `HasCycleOfLength` agree verbatim with
`648fe57a5`. The graphs are finite, simple, connected and of diameter at most
four. A dyadic cycle is a Mathlib `Walk.IsCycle` of length `2 ^ k`. S and M
retain their four- or eight-cycle conclusions above order 40. Triangles and adjacent hubs are allowed.
The changes to [Statements.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/Statements.lean)
relative to the resumed branch are confined to comments.

The direct proofs now also supply each of the original restricted inputs by name.
The following are corollaries, so the direct proofs depend on none of them.

| Proposition | Unconditional proof | Domain of the restriction |
|---|---|---|
| `SingleHubSmall` | `singleHubSmall` | S, a vertex at distance four from the hub, order at most 40 |
| `MixedHubSmall` | `mixedHubSmall` | M, order at most 40 |
| `TwoDegreeFourSmall` | `twoDegreeFourSmall` | T, nonadjacent hubs, order at most 40 |
| `TwoDegreeFourAdjacent` | `twoDegreeFourAdjacent` | T, adjacent hubs at every order |

The finite gap inputs `singleHubGap`, `twoDegreeFourGap` and `mixedHubGap`
are already unconditional. The general results `DucoffeDumitruOrder40`
and `DucoffeDumitruCubic48` are absent from the headline's hypotheses.
For the **separate** general Theorem 5.1(1), the remaining input can be stated
as `DucoffeDumitruMin 38 40`. In the structurally reduced version, for **each**
`n ∈ {39, 40}` and every simple graph `G` on `Fin n` with decidable adjacency and
`G.maxDegree ≤ 9`, it suffices to prove `¬DucoffeDumitru.IsReducedMinCounterexample G`.
The formal reduction is `DucoffeDumitru.theorem51_part1_of_bounded38`.
The alternative bounded search in §XIII.1 permits a different choice of E₁
or E₂ at the two orders. No proof of the full cubic bound through 48 or the
bipartite bound through 66 is claimed.

### Fresh strict build

The build used the pin in §XIII.3 via `~/.elan/bin`, with an empty project
build directory. All nine cached dependency revisions matched the manifest.
Lake initially tried to change a Git URL in the read-only package cache
and stopped before compiling any project module. The successful invocation
used `--packages` to point Lake at the same pinned directories. The cache,
repository configuration and manifest were unchanged. The scratch Lake
configuration had SHA-256
`38e22c7031a4cf368d6b4a8d0be35f4fde61b5126549a4e69878acd2c8262631`.
Each stage held `flock /tmp/math-lean-build.lock` and checked for more
than 100 GiB free on the build volume. The six stages took 7 h 25 min
51.762 s of wall time in total, excluding waits for the lock.

| Stage | Lake jobs | Newly built scoped modules | Elapsed | Exit |
|---|---:|---:|---:|---:|
| Orders38, Orders40, Case9, Case7, High8, Case6, High7, Case5 and coverage | 2,623 | 1,421 | 0:24:57.505 | 0 |
| High6 and High5 | 4,371 | 3,151 | 0:54:59.299 | 0 |
| Case3 | 8,285 | 7,065 | 2:05:48.207 | 0 |
| High4 | 9,228 | 8,008 | 2:15:27.881 | 0 |
| DucoffeDumitru | 20,975 | 126 | 0:07:00.329 | 0 |
| DiameterFour umbrella, including Pair4 and Pair5 | 24,618 | 3,569 | 1:37:38.541 | 0 |

The scoped build included all 19,614 general certificate shards in §XIII.2,
plus 1,471 Pair4 and 1,343 Pair5 shards. Counts from the Lean terms give
289,005 general proofs and 43,035 pair proofs including roots. All 14
families satisfy both checks that terminal leaves equal splits plus roots
and proofs equal cut references plus roots. Lake reported 32 distinct
advisories about Mathlib modules using the module system. No other warnings
occurred. Lean project modules used `-DwarningAsError=true`.

The only subsequent scoped change was removal of a trailing blank line
in `L2Chart.lean` at `6b7e1e115091ea0d3870bc70758b9927159292b4`.
The final directory tree is `194727520d0654cb426272b6757dcad9b8f34e1b`.
Lake rebuilt that module on rerunning the strict umbrella target, which
passed again in 26.373 seconds (24,618 jobs). The full PR diff passed
`git diff --no-renames --check`.

For a single-pass reproduction, use the checkout of `6b7e1e115` and a fresh
`T` on the build volume. Set `PACKAGES` to the absolute path of the pinned
package cache. The following uses only the scoped sources and the three
project configuration files.

```sh
set -eu
export PATH="$HOME/.elan/bin:$PATH" TMPDIR="$T/tmp" LEAN_NUM_THREADS=16
mkdir -p "$TMPDIR"
d=lean/MathProofs/ErdosGyarfas/DiameterFour
cp -a --parents "$d" "$d.lean" lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json "$T/"
cd "$T/lean"
mkdir -p .lake
ln -s "$PACKAGES" .lake/packages
sed '/^lean_lib MathProofs where$/a\  moreLeanArgs := #["-DwarningAsError=true"]' lakefile.lean > lakefile.strict.lean
python3 - <<'PY'
import json, pathlib, subprocess
m = json.loads(pathlib.Path('lake-manifest.json').read_text())
entries = []
for p in m['packages']:
    src = (pathlib.Path('.lake/packages') / p['name']).resolve()
    rev = subprocess.check_output(['git', '-c', 'core.hooksPath=/dev/null', '-C', str(src), 'rev-parse', 'HEAD'], text=True)
    assert rev.strip() == p['rev']
    entries.append(dict(type='path', dir=str(src), **{k: p[k] for k in ('name', 'scope', 'configFile', 'manifestFile', 'inherited')}))
pathlib.Path('../deps.json').write_text(json.dumps(dict(version=m['version'], packages=entries)))
PY
exec 9</tmp/math-lean-build.lock
flock 9
test "$(df --output=avail -B1 . | tail -1)" -gt 107374182400
lake --packages="$T/deps.json" -f lakefile.strict.lean build MathProofs.ErdosGyarfas.DiameterFour
flock -u 9
```

### Final source and axiom audit

The final export matched all 23,343 Git blobs, including the toolchain,
Lake configuration and manifest. Both scans from §XI.4 returned no
matches across the scoped sources and umbrella. In particular the counts
of `sorry`, `admit` and `native_decide` are all zero.

The source tree, transitive imports, fresh compilation logs, final
`.olean` files and audited modules agree on the same 23,340 names.
The sorted list of dotted module names, one per line with a final LF,
has SHA-256 `09931c41eaed4ac911409afb756e5bbe4de141ec007f2fe48a3e5e89ebe2fc6d`.

| Check | Result |
|---|---:|
| Scoped declarations | 1,047,069 |
| Theorems | 702,467 |
| Declarations without axiom dependencies | 347,475 |
| Direct axioms, opaque declarations, unsafe definitions | 0 |
| Compiler-generated partial helpers ending in `._unsafe_rec` | 11 |
| Nonstandard axiom dependencies | 0 |
| Named `#print axioms` checks | 132 of 132 |

Every named check returned exactly `[propext, Classical.choice, Quot.sound]`.
These include `allThreeTheorems`, its three components, the four restrictions,
all ten new families, the order-38 theorem and the remaining general reductions.
`Lean.collectAxioms` checked the dependencies of every scoped declaration.
The union was the same three axioms.

The first scratch audit printed the named checks but failed to elaborate
its untyped counters. Explicit `Nat` annotations fixed the driver. The full
rerun on the final umbrella exited 0 in 7.659 seconds. The driver has SHA-256
`c3fe0fa04dd9547f9686dc6700f6c1f8a1cb1d55f4d3e1d71b47b1125603862c`.
The output has SHA-256
`35b62fcc73f4fdfe0ed41623884de1a0bec22b08f5adccc54a69558bab0f7d54`.

<details>
<summary>Reproduce the final audit in the same scratch build</summary>

Save the Lean block as `$T/Audit.lean`. Run from `$T/lean` with the same environment.

```sh
exec 9</tmp/math-lean-build.lock
flock 9
test "$(df --output=avail -B1 . | tail -1)" -gt 107374182400
LC_ALL=C lake --packages="$T/deps.json" -f lakefile.strict.lean env lean -j1 -DwarningAsError=true "$T/Audit.lean" > "$T/audit.log" 2>&1
flock -u 9
awk '/^Checked /{print $2}' "$T/audit.log" | LC_ALL=C sort | sha256sum
```

```lean
import MathProofs.ErdosGyarfas.DiameterFour
import Lean

open Lean Elab Command
open MathProofs.ErdosGyarfas.DiameterFour
open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

#check allThreeTheorems
#check hasDyadicCycle_of_le_38
#check theorem51_part1_of_boundedTableOne38
#print SingleHubTheorem
#print TwoDegreeFourTheorem
#print MixedHubTheorem
#print axioms radius_three
#print axioms singleHub_four_or_eight_of_gt_38
#print axioms mixedHub_four_or_eight_of_gt_39
#print axioms twoDegreeFour_four_or_eight_of_gt_40_all
#print axioms checkDD_sound
#print axioms hasDyadicCycle_of_le_17
#print axioms Symmetric.check_sound
#print axioms Symmetric.Orders26.covered
#print axioms Symmetric.exclude_minimal
#print axioms hasDyadicCycle_of_le_26
#print axioms IsMinCounterexample.twentyseven_le_card
#print axioms ducoffeDumitruMin_15_26
#print axioms sms_complete
#print axioms Gate.equisat
#print axioms TableOne.e0_equisat
#print axioms TableOne.e1_equisat
#print axioms TableOne.e2_equisat
#print axioms TableOne.closed_iff_noModel
#print axioms TableOne.refutation_e0_of_le_26
#print axioms theorem51_part1_of_sms26
#print axioms theorem51_part2_of_sms
#print axioms theorem51_part3_of_sms
#print axioms singleHubTheorem_of_ddMin26_38
#print axioms mixedHubTheorem_of_ddMin26_39
#print axioms twoDegreeFourTheorem_of_ddMin26_40
#print axioms allThreeTheorems_of_ddMin26_40
#print axioms allThreeTheorems_of_reduced26
#print axioms allThreeTheorems_of_sms26
#print axioms allThreeTheorems_of_tableOne
#print axioms Symmetric.packed_excludes
#print axioms Symmetric.finish_sound
#print axioms Symmetric.exclude_permutation
#print axioms Symmetric.CoveredFrom.mono
#print axioms Symmetric.CoveredFrom.extend
#print axioms Symmetric.CoveredFrom.cycle
#print axioms Symmetric.CoveredFrom.maxDegree_lt
#print axioms Symmetric.Orders33.covered
#print axioms Symmetric.Orders34.covered
#print axioms Symmetric.Orders36.covered
#print axioms Symmetric.Orders38.covered
#print axioms Symmetric.Orders40.covered
#print axioms hasDyadicCycle_of_le_33
#print axioms IsMinCounterexample.thirtyfour_le_card
#print axioms ducoffeDumitruMin_15_33
#print axioms smsRefuted_E0_of_le_33
#print axioms smsRefuted_E1_of_le_33
#print axioms smsRefuted_E2_of_le_33
#print axioms TableOne.refutation_e0_of_le_33
#print axioms TableOne.refutation_e1_of_le_33
#print axioms TableOne.refutation_e2_of_le_33
#print axioms covered_of_le_40
#print axioms IsMinCounterexample.maxDegree_lt_cutoff
#print axioms hasDyadicCycle_of_large_hub
#print axioms TableOne.below_of_avoids
#print axioms TableOne.split_e1
#print axioms TableOne.split_e2
#print axioms theorem51_part1_of_sms33
#print axioms ducoffeDumitruMin_33_of_sms
#print axioms ducoffeDumitruMin_33_of_bounded
#print axioms ducoffeDumitruMin_33_of_tableOne
#print axioms singleHubTheorem_of_ddMin33_38
#print axioms mixedHubTheorem_of_ddMin33_39
#print axioms twoDegreeFourTheorem_of_ddMin33_40
#print axioms allThreeTheorems_of_ddMin33_40
#print axioms allThreeTheorems_of_bounded33
#print axioms allThreeTheorems_of_sms33
#print axioms allThreeTheorems_of_tableOne33
#print axioms allThreeTheorems_of_boundedTableOne33
#print axioms singleHub_of_degree_ge_nine
#print axioms singleHubTheorem_of_bounded33
#print axioms Symmetric.exclude_permutation_of_iso
#print axioms Symmetric.orbit_spec_of_iso
#print axioms Symmetric.Hub.restrict_inv
#print axioms Symmetric.Hub.distant_sound
#print axioms Symmetric.Hub.check_sound
#print axioms Symmetric.Hub.Covered.cycle
#print axioms Symmetric.Hub.Degree4.covered
#print axioms Symmetric.Hub.Degree5.covered
#print axioms Symmetric.Hub.Degree6.covered
#print axioms Symmetric.Hub.Degree7.covered
#print axioms Symmetric.Hub.Degree8.covered
#print axioms singleHubTheorem
#print axioms covered33
#print axioms Symmetric.Hub.PairCovered.cycle
#print axioms Symmetric.Hub.Pair4.covered
#print axioms Symmetric.Hub.Pair5.covered
#print axioms twoDegreeFourTheorem
#print axioms mixedHubTheorem
#print axioms allThreeTheorems
#print axioms singleHubGap
#print axioms twoDegreeFourGap
#print axioms mixedHubGap
#print axioms mixedHubResidualGap41
#print axioms singleHubSmall
#print axioms mixedHubSmall
#print axioms twoDegreeFourSmall
#print axioms twoDegreeFourAdjacent
#print axioms Symmetric.Girth.check_sound
#print axioms Symmetric.Girth.finish_sound
#print axioms Symmetric.Girth.Cases.cycle
#print axioms Symmetric.Girth.Cases.exclude
#print axioms Symmetric.Girth.Cases.incident
#print axioms Symmetric.Girth.cases38
#print axioms Symmetric.Girth.withoutTriangles38
#print axioms covered38
#print axioms covered40
#print axioms general38
#print axioms IsMinCounterexample.thirtynine_le_card
#print axioms hasDyadicCycle_of_le_38
#print axioms ducoffeDumitruMin_15_38
#print axioms ducoffeDumitruMin_33_38
#print axioms smsRefuted_E0_of_le_38
#print axioms smsRefuted_E1_of_le_38
#print axioms smsRefuted_E2_of_le_38
#print axioms TableOne.refutation_e0_of_le_38
#print axioms TableOne.refutation_e1_of_le_38
#print axioms TableOne.refutation_e2_of_le_38
#print axioms ducoffeDumitruOrder40_of_min38
#print axioms theorem51_part1_of_bounded38
#print axioms theorem51_part1_of_sms38
#print axioms theorem51_part1_of_tableOne38
#print axioms theorem51_part1_of_boundedTableOne38
#print axioms Symmetric.Girth.High4.covered
#print axioms Symmetric.Girth.High5.covered
#print axioms Symmetric.Girth.High6.covered
#print axioms Symmetric.Girth.High7.covered
#print axioms Symmetric.Girth.High8.covered
#print axioms Symmetric.Girth.Case3.covered
#print axioms Symmetric.Girth.Case5.covered
#print axioms Symmetric.Girth.Case6.covered
#print axioms Symmetric.Girth.Case7.covered
#print axioms Symmetric.Girth.Case9.covered

run_cmd do
  let env ← getEnv
  let root := `MathProofs.ErdosGyarfas.DiameterFour
  let ms := env.header.moduleNames.filter (root.isPrefixOf ·)
  let mut counts : Nat := 0
  let mut thms : Nat := 0
  let mut helpers : Nat := 0
  let mut free : Nat := 0
  let mut used : NameSet := {}
  for m in ms do
    let some index := env.getModuleIdx? m | throwError "Missing module {m}"
    let names := env.header.moduleData[index.toNat]!.constNames
    counts := counts + names.size
    for n in names do
      let some decl := env.find? n | throwError "Missing declaration {n}"
      match decl with
      | .axiomInfo _ | .opaqueInfo _ => throwError "Direct axiom or opaque declaration {n}"
      | .thmInfo _ => thms := thms + 1
      | .defnInfo d =>
        if d.safety == .unsafe then throwError "Unsafe declaration {n}"
        if d.safety == .partial then
          unless n.toString.endsWith "._unsafe_rec" do throwError "Unexpected partial definition {n}"
          helpers := helpers + 1
      | _ => pure ()
      let ax ← Lean.collectAxioms n
      if ax.isEmpty then free := free + 1
      for a in ax do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "{n} uses {a}"
        used := used.insert a
    logInfo m!"Checked {m} {names.size}"
  logInfo m!"Modules {ms.size}, declarations {counts}, theorems {thms}, axiom-free {free}, compiler helpers {helpers}, axiom union {used.toList}"
```

</details>

### Integration and preprint

| Merge | Master | Distinct nonblank catalogue lines | Distinct catalogue link destinations | Lean imports |
|---|---|---:|---:|---:|
| `6d7cbc037` | `4b9a3b572` | 250 | 350 | 81 |
| `528ebef81` | `c5a43f5eb` | 251 | 356 | 82 |
| `918dbac81` | `066c1491d` | 252 | 364 | 82 |

The import and link sets are exact parent unions at each merge. The
introductory catalogue line includes the hub preprint alongside the
other manuscripts. No other nonblank catalogue line was lost.
Git hooks were disabled. The dossier and generators are unchanged
from the resumed branch. No fetched scripts were run on bakkie.

Both files in §XIII.5 are byte-identical to the twice-reproduced
`905a5c602` version. The PDF still has 36 pages and 462,700 bytes.
No manuscript change or regeneration was needed. This receipt covers the
local strict target and axiom audit. It makes no claim of a new independent
LeanChecker replay or GitHub Actions run for tranche 12.
