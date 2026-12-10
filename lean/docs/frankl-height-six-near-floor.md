# Height-six Frankl counterexamples near the floor (PR #138)

**[PROVED]** `FranklHeightSix.tian_bound` in [FranklHeightSix/Main.lean](../MathProofs/FranklHeightSix/Main.lean): every minimum counterexample of height at most six on `n` points has at least `4n - 2` members.

**[CONDITIONAL]** `FranklHeightSix.floor_bound`: assuming the height-five theorem `HeightFive`, every such counterexample has at least `4n + 2` members. These are the first two of the PR's six size bands (`EXCLUDE-FLOOR.md`).

**[CONDITIONAL]** `FranklHeightSix.third_band_bound`: assuming `HeightFive`, every such counterexample has at least `4n + 4` members. This is the third band, `|F| = 4n + 2` (`EXCLUDE-NEXT.md`). Its core, `IsMinimum.card_ne_four_mul_add_two` in [FranklHeightSix/ThirdBand.lean](../MathProofs/FranklHeightSix/ThirdBand.lean), needs only `n ≥ 8`, which is where `HeightFive` enters.

**[CONDITIONAL]** `FranklHeightSix.fourth_band_bound`: assuming `HeightFive`, every such counterexample has at least `4n + 6` members. This is the fourth band, `|F| = 4n + 4` (`EXCLUDE-S3.md`). Its core, `IsMinimum.card_ne_four_mul_add_four` in [FranklHeightSix/FourthBand.lean](../MathProofs/FranklHeightSix/FourthBand.lean), again needs only `n ≥ 8`. The PR's argument for this band also uses the Vučković–Živković twelve-element theorem and Vaughan's three-sets theorem. The Lean proof uses neither: a trace-weight bound replaces them (`FourthBand/Scalar.lean`).

**[CONDITIONAL]** `FranklHeightSix.fifth_band_bound`: assuming `HeightFive`, the Vučković–Živković theorem `FranklTwelve` and `FifthBandRest`, every such counterexample has at least `4n + 8` members. This is the fifth band, `|F| = 4n + 6` (`s4/EXCLUDE-S4.md`), except two of its cases. Its core, `IsMinimum.card_ne_four_mul_add_six` in [FranklHeightSix/FifthBand.lean](../MathProofs/FranklHeightSix/FifthBand.lean), needs `n ≥ 13`, which `FranklTwelve` gives, as in the PR. `FifthBandRest` excludes the two cases.

**[CONDITIONAL]** `FranklHeightSix.headline_of_bandRests`: `HeightFive`, `FranklTwelve`, `FifthBandRest` and `SixthBandRest` together imply `Headline`. For the sixth band, `IsMinimum.card_ne_four_mul_add_eight` in [FranklHeightSix/SixthBand.lean](../MathProofs/FranklHeightSix/SixthBand.lean) proves three of its six cases for `n ≥ 13`, and `SixthBandRest` excludes the other three.

**[CONDITIONAL]** `FranklHeightSix.headline_of_lastTwoBandsExcluded`: `HeightFive` and `LastTwoBandsExcluded` together imply `Headline`. `bandRests_of_lastTwoBandsExcluded` shows that `LastTwoBandsExcluded` implies `FifthBandRest` and `SixthBandRest`. Given `HeightFive`, `remainingBandsExcluded_iff` shows that the first tranche's gap `RemainingBandsExcluded` is equivalent to `LastTwoBandsExcluded`.

**Not proved:** `FranklHeightSix.Headline`, the PR's title claim `|F| ≥ 4n + 10`, is stated exactly but not proved. Given the two published inputs `HeightFive` and `FranklTwelve`, what is missing is exactly `FifthBandRest` and `SixthBandRest`. These are five cases of the bands `|F| = 4n + 6, 4n + 8` (see "The remaining gap" below).

All theorems are kernel-checked. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`. They use no `sorry`, no `native_decide` and no `decide +kernel`.

## The statement

All definitions are in [Basic.lean](../MathProofs/FranklHeightSix/Basic.lean). Families are `Finset (Finset α)`, so their members are automatically distinct.

| Name | Meaning |
|---|---|
| `ground F` | The universe `⋃ F`. Its size is `n`. |
| `freq F x` | The number of members containing `x`. |
| `UnionClosed F` | `A ∪ B ∈ F` for all members `A`, `B`. |
| `HeightLE F h` | Every chain of members under `⊆` has at most `h` members. "Height" counts members, as in the PR. For example, the seven-chain contradicts height six. |
| `Counterexample h F` | `F` is nonempty, every member is nonempty, `F` is union-closed, `HeightLE F h` holds, and `2 · freq F x ≤ \|F\|` for every `x`, so no element lies in a strict majority of members. |
| `IsMinimum h F` | `F` is a `Counterexample h`. Among all counterexamples of height at most `h` over the same type, it has the fewest members, and among those of the same size, the smallest universe. |
| `Headline` | `∀ F : Finset (Finset ℕ), IsMinimum 6 F → 4 n + 10 ≤ \|F\|` |
| `HeightFive` | `∀ G : Finset (Finset ℕ), ¬ Counterexample 5 G`. This is the empty-set-free strict-majority theorem for height at most five that the PR cites. |
| `FranklTwelve` | `∀ G : Finset (Finset ℕ), UnionClosed G → (∃ A ∈ G, A.Nonempty) → \|⋃ G\| ≤ 12 → ∃ x, \|G\| ≤ 2 · freq G x`. This is the Vučković–Živković theorem, Frankl's conjecture on at most twelve points, which the PR cites to get `n ≥ 13`. |
| `CriticalPair F x y k` | `\|F\| = 4n + 2k`, `x ≠ y` are undominated points of `U`, `x` is critical (`N11 + N10 = 2n + k`), and `y` lies in more than half of the members avoiding `x` (`2n + k < 2 N01`). Here `N11` counts the members containing `x` and `y`, `N10` those containing `x` but not `y`, and so on. This is the PR's choice of "a critical `x` and an undominated strict majority `y` in the family avoiding `x`". |
| `FifthBandRest` | `∀ F : Finset (Finset ℕ), IsMinimum 6 F →` every `CriticalPair F x y 3` has `N11 + N00 ≤ 2n`. |
| `SixthBandRest` | `∀ F : Finset (Finset ℕ), IsMinimum 6 F →` every `CriticalPair F x y 4` has `N11 < n`: the members containing `x` and `y` are the staircase. |
| `RemainingBandsExcluded` | `∀ F : Finset (Finset ℕ), IsMinimum 6 F →` `\|F\|` is none of `4n + 4`, `4n + 6`, `4n + 8`. These are bands `t = 2n + 2, 2n + 3, 2n + 4`, the gap left by the first tranche. |
| `LastTwoBandsExcluded` | `∀ F : Finset (Finset ℕ), IsMinimum 6 F →` `\|F\|` is neither `4n + 6` nor `4n + 8`. These are bands `t = 2n + 3, 2n + 4`, the gap after the fourth band. |

Every finite family can be relabelled into `ℕ` without changing its size, universe size, height or frequencies. So minimising over families of finite sets of naturals is the PR's notion of a minimum counterexample.

## Proof map

The modules are in `lean/MathProofs/FranklHeightSix/`. The default target builds them, through `Mathproofs.lean` and the umbrella `MathProofs/FranklHeightSix.lean`. Everything except the final endpoints is proved for families over any type with decidable equality.

| Module | Role | Paper step |
|---|---|---|
| `Basic` | Definitions and basic facts: frequency, union closure, height, chains. | |
| `Small` | No member has fewer than three points. Height is at most `n - 2`. `HeightFive` forces `n ≥ 8` and `FranklTwelve` forces `n ≥ 13` (`thirteen_le_ground`, after adding the empty set). | `EXCLUDE-FLOOR.md` ("No F member has size one or two") |
| `Deletion` | Deleting a coordinate injectively, without creating `∅`, gives a counterexample on a smaller universe. | Tian, Lemma 2.1; large-closure deletion |
| `Minimality` | `exists_majority`, `even_card`, `exists_critical`, `separating`, `avoidTop` (`C_a`), undominated coordinates, `exists_undominated_dom`. | Tian, Lemmas 2.1–2.3 |
| `Staircase` | `exists_partner`: an undominated strict-majority partner `y`, chosen by minimality rather than by height five. `stair` and `card_stair`. `tian_bound`. `FloorPair`, `exists_floorPair` (if `\|F\| ≤ 4n`, then `y` is critical and the staircase is exactly the both-containing cell) and `floor_cells`. | Tian, Proposition 2.5; `EXCLUDE-FLOOR.md` "Proof" |
| `Height` | `HeightLE.of_top`, `HeightLE.of_tops` (height lost below a chain of larger members) and `HeightLE.of_lift`. Union-closed families of height at most 1 have at most 1 member. Those of height at most 2 whose members share a set `K` have at most `\|T \ K\| + 1` members, any two of their members have union `T`, and `(\|Q\| - 1)² ≤ Σ \|A\|`. | `HeightTwoFiber.lean`; `EXCLUDE-NEXT.md` "Realized exceptional block" |
| `LargeClosure` | `avoid_heightLE_three`: if `\|U \ C_a\| ≥ 3`, the members avoiding `a` have height at most three. | "Why every actual cross complement has ≤2 points", first paragraph |
| `CrossBound` | `stair_deficit` (deficit cancellation, `δ_z ≥ c_z - 1`), `fiber_card_le`, `cell00_card_le_one`, `principal_card_le` (`\|U \ C_a\| ≤ 2` when a member contains `x` but misses `y` and `a`, and `N11 ≤ n + 3`), `cross_card_le_of_stair` and `cross_card_le`: `\|U \ (X ∪ Y)\| ≤ 2`. | same section, second and third paragraphs; `PRINCIPAL-COMPLEMENTS.md` |
| `LowWeight` | `card_le_six_of_low_weight`. `top_weight`: the total size is at least `3\|G\| + \|⋃ G\| - 3`. | "The low-weight contradiction", case analysis on `\|T\|` |
| `Floor` | `floor_weight`: `W ≤ 2r + n - 2`, by the cell identity, `(r - a)(r - b) ≥ 0` and double counting. `four_mul_add_two_le`. | "The low-weight contradiction", first display |
| `Trim` | Deficit cancellation in cell form (`cells_deficit`). Trimming the maxima `C_y`, `C_x` from the singly-containing cells changes no miss count at a coordinate of `F00`. Averaging over pairs (`avg_sum`, `avg_bound`). | `EXCLUDE-NEXT.md` "Pair and trimming" |
| `Band.Basic` | `BandPair`: distinct undominated `x`, `y` and `\|F\| = 4n + 2k`. `exists_bandPair`: a critical `x` and its partner `y`, with the cell counts. `CriticalPair`: a `BandPair` with `x` critical and `y` in more than half of the members avoiding `x`. The point inequalities, `exists_both_eq_insert`, `pair_le_two`, the low-weight finish `cell00_weight_gt`, and `cell00_top_weight`. | `EXCLUDE-NEXT.md` "Pair and trimming"; `EXCLUDE-S3.md` opening paragraph |
| `Band.Regular` | `not_caseA`, `not_caseB`, `not_caseD`, `not_caseC`: the cases `(N11, N01) = (n - 1, n + k + 1)`, `(n - 1, n + k)` (for `2k + 4 ≤ n`, averaging over `T00 = ⋃ F00` against `top_weight`), `(n - 1, n + k - 1)` (for `k ≤ 4` and `2^(2k - 4) < n + k`: every member of `F10` other than `C_y` meets `T00` in at most `2k - 4` points and completes it to `C_y`, so these `n + k` members are closed under union and number at most `2^(2k - 4)`), and `(n, n + k)` with `E` missing at most `c` points. | "Pair and trimming"; `EXCLUDE-S3.md` "Cases without a realized large exceptional complement"; `s4/EXCLUDE-S4.md` and `s5/EXCLUDE-S5.md`, `p = 0` |
| `Band.Exceptional` | `Exceptional`: `(N11, N01) = (n, n + k)` and `E` misses `b ≥ 3` points. The rectangle (`union_eq`), the averaged sums, a member of `F10` inside `E` (for `k ≤ 3`), the height bound on `D00`, traces, incidence and the trace weight, projection quotas, the attached/atomic split, and `Exceptional.bounds`, which collects them as integer inequalities (`ExceptionalBounds`). | "Realized exceptional block"; `EXCLUDE-S3.md` "The realized block, and the attached branch" |
| `ThirdBand.Scalar` | `hard_case_absurd`: the integer inequalities that end the exceptional case for `k = 1`. | "Attached block", "All-atomic block" |
| `ThirdBand` | `card_ne_four_mul_add_two`: `\|F\| ≠ 4n + 2` when `n ≥ 8`. `four_mul_add_four_le`. | "Statement" |
| `FourthBand.Scalar` | `trace_key` and `fourth_case_absurd`: the integer inequalities that end the exceptional case for `k = 2`, without Vaughan's theorem or `n ≥ 13`. | `EXCLUDE-S3.md` "Atomic block" (replaced) |
| `FourthBand` | `card_ne_four_mul_add_four`: `\|F\| ≠ 4n + 4` when `n ≥ 8`. `four_mul_add_six_le`. | `EXCLUDE-S3.md` last paragraph |
| `FifthBand.Scalar` | `fifth_case_absurd`: the integer inequalities that end the exceptional case for `k = 3` when `n ≥ 13`. They are consistent for some `8 ≤ n ≤ 12`. | `s4/ONE-EXCEPTION.md`, `q = 0` (replaced) |
| `FifthBand` | `card_ne_four_mul_add_six`: `\|F\| ≠ 4n + 6` when `n ≥ 13` and every critical pair has `N11 + N00 ≤ 2n`. | `s4/EXCLUDE-S4.md` |
| `SixthBand` | `card_ne_four_mul_add_eight`: `\|F\| ≠ 4n + 8` when `n ≥ 13` and every critical pair has `N11 < n`. | `s5/EXCLUDE-S5.md`, `p = 0` |
| `Main` | `tian_bound`, `floor_bound`, `third_band_bound`, `fourth_band_bound`, `fifth_band_bound`, `FifthBandRest`, `SixthBandRest`, `headline_of_bandRests`, `bandRests_of_lastTwoBandsExcluded`, `RemainingBandsExcluded`, `LastTwoBandsExcluded`, `headline_of_lastTwoBandsExcluded`, `remainingBandsExcluded_iff`, `headline_of_remainingBandsExcluded`. | |

## Scope

- **Height five is a hypothesis.** `floor_bound` takes `HeightFive` as an argument, as the PR does ("Assume the known empty-set-free height-five theorem"). The PR cites Shimizu's Lean-verified proof (Zenodo 23244603, aiXiv 2610.01371, Lean 4.34.1) and Wang's preprint (Zenodo 23252932). Neither is imported here, so the Lean development does not check that `HeightFive` matches their encoding. The proof uses `HeightFive` only through `Counterexample.eight_le_ground`, to get `n ≥ 8`, in `floor_bound`, `third_band_bound`, `fourth_band_bound` and, through them, `fifth_band_bound` and `headline_of_bandRests`. The partner `y` is chosen by minimality, as in `PRINCIPAL-COMPLEMENTS.md`, not by height five.
- **The fourth band without published inputs.** `EXCLUDE-S3.md` uses the Vučković–Živković theorem for `n ≥ 13` and Vaughan's theorem for the excess bound `W - 3n ≥ 10`. The Lean proof of that band needs neither. Each member of `F00` not inside `E` meets `U \ E` in at least `b - κ` points (`Exceptional.trace_weight`). Eliminating `uv` from the two averaged bounds then gives `bW + 2(b - κ)(n - d) ≤ 2b(n + 2)` (`trace_key`), which closes every case from `n ≥ 8`.
- **The twelve-element theorem is a hypothesis.** `FranklTwelve` states the Vučković–Živković theorem (the 12-element case of Frankl's conjecture) in its standard form. It is not proved or imported here. `fifth_band_bound` uses it only through `Counterexample.thirteen_le_ground`, to get `n ≥ 13`, as `s4/EXCLUDE-S4.md` does. The bound is needed: for some `8 ≤ n ≤ 12` the integer facts of the band-5 exceptional case are consistent. `FranklTwelve` alone also gives `n ≥ 8`, but the development keeps `HeightFive` wherever the PR uses it.
- **The fifth and sixth bands without Vaughan's theorem.** The formalized cases use neither Vaughan's theorem nor a census. Case `(p, q) = (0, 1)` uses the top of `F00` (`top_weight`) where `s4/EXCLUDE-S4.md` and `s5/EXCLUDE-S5.md` use Vaughan. Case `(0, 2)` is the proper-fibre argument of `s5/EXCLUDE-S5.md` (`DeficitTwo.lean`, `proper_fiber_cap`) for both bands. It bounds `|A ∩ T00|` by `m + 2k - n - 2`, relative to `m = |T00|`, so the dossier's separate case `m ≤ 8` in the sixth band, which uses Vaughan, is not needed. Case `(1, 0)` of the fifth band uses the trace weight, as in the fourth band.
- **The remaining gap.** Write `N11 = n - 1 + p` and `N00 = n - 1 + p + q` for a critical pair, so `p + q ≤ 2`. The open cases are:
  - fifth band: `(p, q) = (1, 1)` and `(2, 0)`, which are exactly `N11 + N00 > 2n`;
  - sixth band: `(1, 0)`, `(1, 1)` and `(2, 0)`, which are exactly `N11 ≥ n`.

  `FifthBandRest` and `SixthBandRest` assume exactly that these cases do not occur. The PR's arguments for them (`s4/ONE-EXCEPTION.md` with `q = 1`, `ONE-LARGE-REALIZED.md`, `INCOMPARABLE.md`, `NESTED-BOTH.md`, `ASYMPTOTIC.md`, `FINITE-METHOD.md`, and the `s5/` files) are not formalized. They also rely on:
  - Vaughan's three-sets theorem;
  - exact C++ censuses up to `n = 511` and `n = 1023`.

  In the sixth band's case `(1, 0)`, an extra member `E` missing at most two points closes by `not_caseC`, but the exceptional subcase does not close like the fifth band's: the integer facts `ExceptionalBounds` with `R = n + 3` are consistent at `n = 13`, for example with `b = 4`, `d = 5`, `u = 8`, `v = 9`, `W = 16`, `W_t = 44` and `T = 25`. `VERIFY-138.md` records the paper audit and the census replays.
- **Other material.** `PRINCIPAL-COMPLEMENTS.md` (`|U \ C_a| ≤ 2` for every `a`) is formalized only in the form the band arguments use (`IsMinimum.principal_card_le`). `PRIVATE-MOMENTS.md` is not formalized.
- **Dossier files.** The dossier's own Lean files under `research/dossiers/frankl-height-six-near-floor/` stay outside the `lean/` package, so CI does not build them. `VERIFY-138.md` records that they compile on both the PR pin and the master pin.

The preprint is [`preprints/frankl-height-six-near-floor-December-10-2026/`](../../preprints/frankl-height-six-near-floor-December-10-2026/). `VERIFY-138.md` at the repository root records the build, axiom and replay evidence.
