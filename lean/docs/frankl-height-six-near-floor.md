# Height-six Frankl counterexamples near the floor (PR #138)

**[PROVED]** `FranklHeightSix.tian_bound` in [FranklHeightSix/Main.lean](../MathProofs/FranklHeightSix/Main.lean): every minimum counterexample of height at most six on `n` points has at least `4n - 2` members.

**[CONDITIONAL]** `FranklHeightSix.floor_bound`: assuming the height-five theorem `HeightFive`, every such counterexample has at least `4n + 2` members. These are the first two of the PR's six size bands (`EXCLUDE-FLOOR.md`).

**[CONDITIONAL]** `FranklHeightSix.headline_of_upperBandsExcluded`: `HeightFive` and `UpperBandsExcluded` together imply `Headline`.

**Not proved:** `FranklHeightSix.Headline`, the PR's title claim `|F| ≥ 4n + 10`, is stated exactly but not proved. What is missing is exactly `UpperBandsExcluded`: the four bands `|F| = 4n + 2, 4n + 4, 4n + 6, 4n + 8`.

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
| `UpperBandsExcluded` | `∀ F : Finset (Finset ℕ), IsMinimum 6 F →` `|F|` is none of `4n + 2`, `4n + 4`, `4n + 6`, `4n + 8`. These are bands `t = 2n + 1, …, 2n + 4`. |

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
| `Height` | `HeightLE.of_top`. Union-closed families of height at most 1 have at most 1 member. Those of height at most 2 whose members share a set `K` have at most `|T \ K| + 1` members. | `HeightTwoFiber.lean` |
| `LargeClosure` | `avoid_heightLE_three`: if `|U \ C_a| ≥ 3`, the members avoiding `a` have height at most three. | "Why every actual cross complement has ≤2 points", first paragraph |
| `CrossBound` | `stair_deficit` (deficit cancellation, `δ_z ≥ c_z - 1`), `fiber_card_le`, `cell00_card_le_one`, and `cross_card_le`: `|U \ (X ∪ Y)| ≤ 2`. | same section, second and third paragraphs |
| `LowWeight` | `card_le_six_of_low_weight`. | "The low-weight contradiction", case analysis on `|T|` |
| `Floor` | `floor_weight`: `W ≤ 2r + n - 2`, by the cell identity, `(r - a)(r - b) ≥ 0` and double counting. `four_mul_add_two_le`. | "The low-weight contradiction", first display |
| `Main` | `tian_bound`, `floor_bound`, `UpperBandsExcluded`, `headline_of_upperBandsExcluded`. | |

## Scope

- **Height five is a hypothesis.** `floor_bound` takes `HeightFive` as an argument, as the PR does ("Assume the known empty-set-free height-five theorem"). The PR cites Shimizu's Lean-verified proof (Zenodo 23244603, aiXiv 2610.01371, Lean 4.34.1) and Wang's preprint (Zenodo 23252932). Neither is imported here, so the Lean development does not check that `HeightFive` matches their encoding. The proof uses `HeightFive` only once, in `Small.eight_le_ground`, to get `n ≥ 8`. The partner `y` is chosen by minimality, as in `PRINCIPAL-COMPLEMENTS.md`, not by height five.
- **Upper bands.** `EXCLUDE-NEXT.md`, `EXCLUDE-S3.md`, `s4/` and `s5/` are not formalized. They also rely on:
  - the Vučković–Živković 12-element theorem (bands 4–6);
  - Vaughan's three-sets theorem (bands 4–6);
  - exact C++ censuses (bands 5–6).

  `VERIFY-138.md` records the paper audit and the census replays.
- **Other material.** `PRINCIPAL-COMPLEMENTS.md` (`|U \ C_a| ≤ 2` for every `a`) and `PRIVATE-MOMENTS.md` are not formalized.
- **Dossier files.** The dossier's own Lean files under `research/dossiers/frankl-height-six-near-floor/` stay outside the `lean/` package, so CI does not build them. `VERIFY-138.md` records that they compile on both the PR pin and the master pin.

The preprint is [`preprints/frankl-height-six-near-floor-December-10-2026/`](../../preprints/frankl-height-six-near-floor-December-10-2026/). `VERIFY-138.md` at the repository root records the build, axiom and replay evidence.
