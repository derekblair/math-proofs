# Height-six Frankl counterexamples near the floor (PR #138)

**[PROVED]** `FranklHeightSix.tian_bound` in [FranklHeightSix/Main.lean](../MathProofs/FranklHeightSix/Main.lean): every minimum counterexample of height at most six on `n` points has at least `4n - 2` members.

**[CONDITIONAL]** `FranklHeightSix.floor_bound`: assuming the height-five theorem `HeightFive`, every such counterexample has at least `4n + 2` members. These are the first two of the PR's six size bands (`EXCLUDE-FLOOR.md`).

**[CONDITIONAL]** `FranklHeightSix.third_band_bound`: assuming `HeightFive`, every such counterexample has at least `4n + 4` members. This is the third band, `|F| = 4n + 2` (`EXCLUDE-NEXT.md`). Its core, `IsMinimum.card_ne_four_mul_add_two` in [FranklHeightSix/ThirdBand.lean](../MathProofs/FranklHeightSix/ThirdBand.lean), needs only `n ≥ 8`, which is where `HeightFive` enters.

**[CONDITIONAL]** `FranklHeightSix.headline_of_remainingBandsExcluded`: `HeightFive` and `RemainingBandsExcluded` together imply `Headline`.

**Not proved:** `FranklHeightSix.Headline`, the PR's title claim `|F| ≥ 4n + 10`, is stated exactly but not proved. What is missing is exactly `RemainingBandsExcluded`: the three bands `|F| = 4n + 4, 4n + 6, 4n + 8`.

All theorems are kernel-checked. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`. They use no `sorry`, no `native_decide` and no `decide +kernel`.

## The statement

All definitions are in [Basic.lean](../MathProofs/FranklHeightSix/Basic.lean). Families are `Finset (Finset α)`, so their members are automatically distinct.

| Name | Meaning |
|---|---|
| `ground F` | The universe `⋃ F`. Its size is `n`. |
| `freq F x` | The number of members containing `x`. |
| `UnionClosed F` | `A ∪ B ∈ F` for all members `A`, `B`. |
| `HeightLE F h` | Every chain of members under `⊆` has at most `h` members. "Height" counts members, as in the PR. For example, the seven-chain contradicts height six. |
| `Counterexample h F` | `F` is nonempty, every member is nonempty, `F` is union-closed, `HeightLE F h` holds, and `2 · freq F x ≤ |F|` for every `x`, so no element lies in a strict majority of members. |
| `IsMinimum h F` | `F` is a `Counterexample h`. Among all counterexamples of height at most `h` over the same type, it has the fewest members, and among those of the same size, the smallest universe. |
| `Headline` | `∀ F : Finset (Finset ℕ), IsMinimum 6 F → 4 n + 10 ≤ |F|` |
| `HeightFive` | `∀ G : Finset (Finset ℕ), ¬ Counterexample 5 G`. This is the empty-set-free strict-majority theorem for height at most five that the PR cites. |
| `RemainingBandsExcluded` | `∀ F : Finset (Finset ℕ), IsMinimum 6 F →` `|F|` is none of `4n + 4`, `4n + 6`, `4n + 8`. These are bands `t = 2n + 2, 2n + 3, 2n + 4`. |

Every finite family can be relabelled into `ℕ` without changing its size, universe size, height or frequencies. So minimising over families of finite sets of naturals is the PR's notion of a minimum counterexample.

## Proof map

The modules are in `lean/MathProofs/FranklHeightSix/`. The default target builds them, through `Mathproofs.lean` and the umbrella `MathProofs/FranklHeightSix.lean`. Everything except the final endpoints is proved for families over any type with decidable equality.

| Module | Role | Paper step |
|---|---|---|
| `Basic` | Definitions and basic facts: frequency, union closure, height, chains. | |
| `Small` | No member has fewer than three points. Height is at most `n - 2`. `HeightFive` forces `n ≥ 8`. | `EXCLUDE-FLOOR.md` ("No F member has size one or two") |
| `Deletion` | Deleting a coordinate injectively, without creating `∅`, gives a counterexample on a smaller universe. | Tian, Lemma 2.1; large-closure deletion |
| `Minimality` | `exists_majority`, `even_card`, `exists_critical`, `separating`, `avoidTop` (`C_a`), undominated coordinates, `exists_undominated_dom`. | Tian, Lemmas 2.1–2.3 |
| `Staircase` | `exists_partner`: an undominated strict-majority partner `y`, chosen by minimality rather than by height five. `stair` and `card_stair`. `tian_bound`. `FloorPair`, `exists_floorPair` (if `|F| ≤ 4n`, then `y` is critical and the staircase is exactly the both-containing cell) and `floor_cells`. | Tian, Proposition 2.5; `EXCLUDE-FLOOR.md` "Proof" |
| `Height` | `HeightLE.of_top`, `HeightLE.of_tops` (height lost below a chain of larger members) and `HeightLE.of_lift`. Union-closed families of height at most 1 have at most 1 member. Those of height at most 2 whose members share a set `K` have at most `|T \ K| + 1` members, any two of their members have union `T`, and `(|Q| - 1)² ≤ Σ |A|`. | `HeightTwoFiber.lean`; `EXCLUDE-NEXT.md` "Realized exceptional block" |
| `LargeClosure` | `avoid_heightLE_three`: if `|U \ C_a| ≥ 3`, the members avoiding `a` have height at most three. | "Why every actual cross complement has ≤2 points", first paragraph |
| `CrossBound` | `stair_deficit` (deficit cancellation, `δ_z ≥ c_z - 1`), `fiber_card_le`, `cell00_card_le_one`, `principal_card_le` (`|U \ C_a| ≤ 2` when a member contains `x` but misses `y` and `a`, and `N11 ≤ n + 3`), `cross_card_le_of_stair` and `cross_card_le`: `|U \ (X ∪ Y)| ≤ 2`. | same section, second and third paragraphs; `PRINCIPAL-COMPLEMENTS.md` |
| `LowWeight` | `card_le_six_of_low_weight`. | "The low-weight contradiction", case analysis on `|T|` |
| `Floor` | `floor_weight`: `W ≤ 2r + n - 2`, by the cell identity, `(r - a)(r - b) ≥ 0` and double counting. `four_mul_add_two_le`. | "The low-weight contradiction", first display |
| `Trim` | Deficit cancellation in cell form (`cells_deficit`). Trimming the maxima `C_y`, `C_x` from the singly-containing cells changes no miss count at a coordinate of `F00`. Averaging over pairs (`avg_sum`, `avg_bound`). | `EXCLUDE-NEXT.md` "Pair and trimming" |
| `ThirdBand.Basic` | `ThirdPair`: `x` critical, `y` its partner, `|F| = 4n + 2`. `exists_thirdPair` and the cell counts. The point inequalities, `exists_both_eq_insert`, `pair_le_two`, and the low-weight finish `cell00_weight_gt`. | "Pair and trimming" |
| `ThirdBand.Regular` | `not_caseA`, `not_caseB`, `not_caseC`: the cases `(N11, N01) = (n - 1, n + 2)`, `(n - 1, n + 1)`, and `(n, n + 1)` with `E` missing at most three points. | "Pair and trimming" |
| `ThirdBand.Scalar` | `hard_case_absurd`: the integer inequalities that end the exceptional case. | "Attached block", "All-atomic block" |
| `ThirdBand.Exceptional` | `Exceptional`: `(N11, N01) = (n, n + 1)` and `E` misses `b ≥ 4` points. The rectangle (`union_eq`), the averaged sums, a member of `F10` inside `E`, the height bound on `D00`, traces and incidence, projection quotas, the attached/atomic split, and `Exceptional.false`. | "Realized exceptional block", "Attached block", "All-atomic block" |
| `ThirdBand` | `card_ne_four_mul_add_two`: `|F| ≠ 4n + 2` when `n ≥ 8`. `four_mul_add_four_le`. | "Statement" |
| `Main` | `tian_bound`, `floor_bound`, `third_band_bound`, `RemainingBandsExcluded`, `headline_of_remainingBandsExcluded`. | |

## Scope

- **Height five is a hypothesis.** `floor_bound` takes `HeightFive` as an argument, as the PR does ("Assume the known empty-set-free height-five theorem"). The PR cites Shimizu's Lean-verified proof (Zenodo 23244603, aiXiv 2610.01371, Lean 4.34.1) and Wang's preprint (Zenodo 23252932). Neither is imported here, so the Lean development does not check that `HeightFive` matches their encoding. The proof uses `HeightFive` only through `Counterexample.eight_le_ground`, to get `n ≥ 8`, in both `floor_bound` and `third_band_bound`. The partner `y` is chosen by minimality, as in `PRINCIPAL-COMPLEMENTS.md`, not by height five.
- **Remaining bands.** `EXCLUDE-S3.md`, `s4/` and `s5/` are not formalized. They also rely on:
  - the Vučković–Živković 12-element theorem (bands 4–6);
  - Vaughan's three-sets theorem (bands 4–6);
  - exact C++ censuses (bands 5–6).

  `VERIFY-138.md` records the paper audit and the census replays.
- **Other material.** `PRINCIPAL-COMPLEMENTS.md` (`|U \ C_a| ≤ 2` for every `a`) is formalized only in the form the third band uses (`IsMinimum.principal_card_le`). `PRIVATE-MOMENTS.md` is not formalized.
- **Dossier files.** The dossier's own Lean files under `research/dossiers/frankl-height-six-near-floor/` stay outside the `lean/` package, so CI does not build them. `VERIFY-138.md` records that they compile on both the PR pin and the master pin.

The preprint is [`preprints/frankl-height-six-near-floor-December-10-2026/`](../../preprints/frankl-height-six-near-floor-December-10-2026/). `VERIFY-138.md` at the repository root records the build, axiom and replay evidence.
