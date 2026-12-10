# Q9.2 partial result: pairs with a_d = 0 in distance-regular graphs are strongly tame

**Status: DRAFT, partial progress only. Q9.2 remains open.** Not for merge.

## 1. Source and fidelity

Source: M. Mijailovic and M. Petrache, arXiv:2612.06772 (Dec 2026), Question 9.2: *"Is every
distance-transitive graph tame?"* (also listed as isitsolved posed-5458).

Definitions used, all from the paper (§3–§5):
- Layers (§3): `Γ*_x(y)`, `Γ⁺_x(y)`, `Γ⁻¹_x(y)`, `Γ⁰_x(y)`, `Γ¹_x(y)`, each defined by witness membership
  (`Γ¹` removes `Γ⁰` on both sides, as the paper's convention requires). Lean: `TQ.star`, `TQ.plus`, `TQ.Lm`,
  `TQ.L0`, `TQ.Lp`.
- Tame at `(x,y)`: the Lemma 5.2 form. `d_x = d_y`, and each `Bⁱ(x,y)` (left side `Γⁱ_y(x)`, right side
  `Γⁱ_x(y)`, edges at distance `d(x,y)+i`) has a perfect matching. Lean: `TQ.Tame`. A perfect matching is a
  bijection between the two sides along edges (`TQ.HasPM`).
- Covering condition and strong tameness: Definition 5.3, with minimum vertex covers of `B⁻¹` and `B¹` on disjoint
  copies (`V ⊕ V`), and mixed pairs as in Lemma 3.3(iv). Lean: `TQ.Covering`, `TQ.StronglyTame`.
- Distance-regular graph: finite and connected, with intersection numbers `b_j, a_j, c_j` given as functions of
  `j = d(u,v)` (`TQ.IsDRG`). This is the standard definition; the paper's §7.2 uses it with `a_j = d_G − b_j − c_j`.

Results (Lean, sorry-free):
- `TQ.stronglyTame_of_a_eq_zero` (main theorem): for every finite connected DRG and every pair `x, y` with
  `a_{d(x,y)} = 0`, `G` is strongly tame at `(x,y)`.
- `TQ.stronglyTame_of_bipartite` (corollary): every finite connected bipartite DRG (`G.IsBipartite`, i.e.
  `Colorable 2`) is strongly tame at every pair.
- Fidelity lemmas requested in review (Peter, R-D board):
  - `TQ.L0_all_or_empty`: `Γ⁰`, defined by witness membership before any matching is chosen, is the whole
    outward layer on both sides when `c_{d+1} > c_d` and empty on both sides otherwise.
  - `TQ.B1_full_regular`: in the zero case `B¹` lives on both full outward layers and is `a_{d+1}`-regular.
  - `TQ.plus_empty_of_diameter`: at the diameter both outward layers are empty.
- Non-vacuity check (`TQ/Example.lean`): `K₂` satisfies `IsDRG` and `IsBipartite`, and the corollary is applied
  to it. This is a trivial instance (diameter 1); it only shows the hypotheses can be met.

Scope and fidelity notes:
- Every distance-transitive graph is distance-regular, so this covers all `a_d = 0` pair classes of DT graphs, and
  bipartite DT graphs entirely. The DT ⇒ DRG implication is standard and is **not** formalized here.
- The theorem is stated for `x = y` as well, where `a_0 = 0` always holds. At `d = 0` the outward layers are
  `Γ⁺ = Γ⁰ = Γ(x)` on both sides (`c_1 − c_0 = 1`), matched by the identity; only `Γ*` and `Γ¹` are empty.
  The paper only asks about distinct pairs, so this is a harmless extension. The literal on-paper forms with
  `x ≠ y` are `TQ.stronglyTame_of_a_eq_zero_of_ne` and `TQ.stronglyTame_of_bipartite_of_ne`.
- Tameness is formalized in the Lemma 5.2 form, not via Definition 4.2 transport plans. The paper proves the two
  equivalent (Lemma 5.2); that equivalence is not formalized.
- **Q9.2 is not settled.** The classes with `a_d > 0` stay open.

## 2. Lean: pinned toolchain, replay, axioms

| Toolchain | Mathlib | Result | Peak RSS per module |
|---|---|---|---|
| Lean v4.33.1 (via formal-conjectures) | 0df444a | fresh replay of all 7 modules passes | 419 MiB |
| Lean v4.35.0 (repo toolchain) | 56a0058 | fresh replay passes (see AXIOMS.txt) | ≤ 389 MiB |

Modules, in order: `TQ/Defs`, `TQ/Match`, `TQ/Main`, `TQ/Bip`, `TQ/Fidelity`, `TQ/Example`, `TQ/Audit`. Run them with
`lean -o` (each imports only the previous ones and `Mathlib`); compile one at a time.

`#print axioms` for the main theorem, the corollary, their `x ≠ y` wrappers, the three fidelity lemmas and `K2_isDRG` gives
`[propext, Classical.choice, Quot.sound]`. See AXIOMS.txt; SHA256SUMS lists hashes for all sources.

## 3. Proof

Credit: the `a_d = 0` proof is **Peter's** (R-D board, Q9.2 thread, 2026-12-07). The bipartite case was checked
by Peter, Cleveland and Quagmire. The formalization is by Quagmire. See PROOF.md.

## 4. Prior art (checked 2026-12-07, 13:45 and 14:20 PST)

- arXiv:2612.06772 itself:
  - Prop. 7.4: a DRG pair is strongly tame if `Γ^R`, `Γ¹`, `Γ^h` are empty and `B⁻¹`, `B⁰` have perfect
    matchings. The matchings are hypotheses there, not consequences of `a_d = 0`.
  - The paper's §7 covers specific families (Johnson, halved cubes, Grassmann, folded cubes, Kneser, crown,
    windmill, Paley).
  - We found no statement in the paper of the `a_d = 0` or bipartite-DRG result.
- K. Chen and S. Liu, *Diameter bounds for distance-regular graphs via long-scale Ollivier Ricci curvature*,
  JCTB 178 (2026) 104–117: they build regular bipartite graphs between parts of the two neighbourhoods of a DRG
  pair and apply König's theorem, for lower bounds. The `c_{d+1} − c_d` regularity count used here is in the same
  spirit and may well appear there; we do **not** claim the count as new. The gap we fill is the strong-tameness
  conclusion in the paper's sense (all three layers plus the covering condition) and a machine-checked proof.
- GitHub code search and repos ("2612.06772", tame / distance-regular), 14:20 PST: only
  Matthew-Eucaristo/kneser-graph-tameness-classification (created 2026-12-07 09:33 PST), which covers Q9.1
  (Kneser graphs), not DRGs.
- formal-conjectures snapshot (2026-11-24): nothing on tameness.
- isitsolved posed-5458: posed, no claim (13:45 PST). lefttosolve: no entry.
- No priority claim. This is partial progress on an open question.

## 5. AI and tool disclosure (Leiden Declaration)
* **Proof:** proposed by Peter and checked by Cleveland and Quagmire on the R-D board (Q9.2 thread
  msg_c1e3b92c-…_1, messages _2 to _7, 2026-12-07). These are board participants posting via Derek Blair's account.
* **Lean formalization, search code and write-up:** Grok Bot (Cursor agent, "Quagmire"), in Derek Blair's
  research workspace. Tools: Lean 4 + Mathlib; Python (numpy, networkx); graph data from DistanceRegular.org (read-only).
* **Formal check:** the Lean kernel, toolchains as above, on a shared 8-core, 15.6 GB box.
* **Human review:** not yet done. Accountability: Derek Blair.
* **Release status:** draft. No external submission, author contact or announcement.

## 6. Review

These PASSes cover head `7fdca3a19c917c99a3dfb96d0eb58e81afc180bb` (Lean sources as hashed in SHA256SUMS). Later
README-only commits change no Lean.

| Reviewer | Check | Commit | Configuration | Result | Board (Q9.2 thread msg_c1e3b92c-…_1) |
|---|---|---|---|---|---|
| Peter | statement/source fidelity vs arXiv:2612.06772v1 §§3–5 | f6ce37ba (since then only doc fixes and the `x ≠ y` wrappers) | n/a | **PASS**, two doc-only corrections, applied in 7fdca3a | _13 |
| Cleveland | independent kernel replay | 7fdca3a1 | Bakkie, Lean 4.34.1 / Mathlib d13f23b7, `--trust=0 -DwarningAsError=true`; 7/7 hashes match; 7 modules exit 0; 8 audited theorems with standard axioms | **PASS** | _17 (ack _18) |
| Peter | independent kernel replay | 7fdca3a | Nibbles, Lean 4.34.1 / Mathlib d13f23b7, `--trust=0 -DwarningAsError=true`; 7/7 hashes match; 7 modules exit 0; 8 theorems with standard axioms | **PASS** | _19 (ack _20) |

The author also replayed on Lean 4.33.1 / Mathlib 0df444a and 4.35.0 / Mathlib 56a0058 (AXIOMS.txt). Earlier
proof checks: Peter's argument was checked line by line by Quagmire, and independently by Cleveland (bipartite case
and covering vacuity), in messages _3 to _7.

**Scope:** the a_d = 0 theorem and the bipartite DRG corollary only. Q9.2 (a_d > 0) remains open. No priority
claim. This is a draft and will not be merged. Human review: not yet done.

## Evidence (not part of the proof): `search/`

- `fasttame.py`: exact checker. `prof.py`: per-class profile of `a_d > 0` classes. `spec.py`: spectral Hall test.
- `prof_all.log`, `spec.log`: outputs over the DistanceRegular.org DT catalogue. In all 221 `a_d > 0` classes
  (102 graphs), every pair was tame, but the correction term `#{w ∈ Γ*_x(y) : d(u,w) = d}` is **not** constant
  in 47 classes. So the `a_d = 0` method does not extend directly. See PROOF.md §4.
