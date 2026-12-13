import MathProofs.ErdosGyarfas.DiameterFour.Reduction
import MathProofs.ErdosGyarfas.DiameterFour.SingleHubFar
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour46
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour44
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub44
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub43
import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex42
import MathProofs.ErdosGyarfas.DiameterFour.SingleHubRim
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub42
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub41
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub45
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub40
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub39

/-!
# All finite-order gap cases discharged unconditionally, plus S ≤ 38, M ≤ 39, and all orders through 31 (PR #140)

The dossier settles each gap proposition of `Statements` by written proofs at its top orders and
by exact C++17 enumeration below them. All written proofs (`SingleHubFar`, `TwoHubs`,
`TwoDegreeFour46`), all single-hub gap orders 41–44 (`SingleHub41`–`SingleHub44`), all
two-degree-four gap orders 42 and 44 (`TwoDegreeFour42`, `TwoDegreeFour44`), and all mixed-hub
gap orders 41, 43, and 45 (`MixedHub41`, `MixedHub43`, `MixedHub45`) are formalized in Lean with
kernel-checked certificates. In addition, `SingleHub40` (`n = 40`) and `SingleHub39` (`n = 39`)
push the unconditional single-hub threshold down to `n > 38`, parity pushes the unconditional
mixed-hub threshold to `n > 39`, and `DucoffeDumitru` formalizes Sections 2–4 of Ducoffe–Dumitru
(arXiv:2609.28594v1) together with the analytical `n ≤ 9` proof (`SmallOrders`) and unconditional
Royle's theorem `n ≤ 15` (`Royle15`).

**Order bounds, unconditional.** For a graph of diameter at most four,

* one hub, others cubic, no `C₄` and no `C₈`: the hub has eccentricity four and the order is at
  most `38` (`card_le_38_of_single_hub`, strengthening `card_le_40_of_single_hub` via
  `SingleHub40.false_of_40` and `SingleHub39.false_of_39`);
* two nonadjacent or adjacent degree-four hubs, others cubic, no `C₄` and no `C₈`: the order is at
  most `40` (`card_le_40_of_two_degree_four`, `card_le_40_of_two_degree_four_all`);
* hubs of degrees four and five, others cubic, no `C₄` and no `C₈`: the order is odd and at most
  `39` (`card_le_39_of_mixed`, strengthening `card_le_40_of_mixed` via `card_odd_of_mixed`).

**The gap cases, adjacent hubs, and minimal-counterexample residual.** All three gap propositions —
`SingleHubGap` (`singleHubGap`), `TwoDegreeFourGap` (`twoDegreeFourGap`), and `MixedHubGap`
(`mixedHubGap`) — together with the order-`> 40` part of `TwoDegreeFourAdjacent`
(`TwoDegreeFourAdj`) are proved unconditionally in Lean, eliminating `DucoffeDumitruCubic48`
completely. The general theorem `DucoffeDumitru.hasDyadicCycle_of_le_31` leaves
`DucoffeDumitruMin 31 38` for S, `DucoffeDumitruMin 31 39` for M and
`DucoffeDumitruMin 31 40` for T and the joint conclusion. `allThreeTheorems_of_tableOne31`
requires a refutation of either E₁ or E₂ at each order from 32 to 40.
`singleHub_of_degree_ge_nine` settles all orders at hub degrees at least nine.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph

universe u

section Bounds

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Single hub.** With no `C₄` and no `C₈`, the hub has eccentricity four and the order is at
most `44`. -/
theorem card_le_44_of_single_hub (hdiam : DiamLE G 4) {h : V} (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) : (∃ x, G.dist h x = 4) ∧ Fintype.card V ≤ 44 := by
  by_cases hecc : ∀ v, G.dist h v ≤ 3
  · rcases radius_three G h hdiam.1 hcub (by omega) hecc with c | c
    · exact absurd c no4
    · exact absurd c no8
  · obtain ⟨x, hx⟩ := not_forall.mp hecc
    have hx4 : G.dist h x = 4 := by have := hdiam.2 h x; omega
    exact ⟨⟨x, hx4⟩, SingleHubFar.card_le_44 hdiam hdeg hcub no4 no8 hx4⟩

/-- **Single hub.** With no `C₄` and no `C₈`, the hub has eccentricity four and the order is at
most `43`: order `44` is `SingleHub44.false_of_44`. -/
theorem card_le_43_of_single_hub (hdiam : DiamLE G 4) {h : V} (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) : (∃ x, G.dist h x = 4) ∧ Fintype.card V ≤ 43 := by
  obtain ⟨hx, hle⟩ := card_le_44_of_single_hub hdiam hdeg hcub no4 no8
  refine ⟨hx, ?_⟩
  by_contra hn
  have h44 : Fintype.card V = 44 := by omega
  exact SingleHub44.false_of_44 hdiam hdeg hcub no4 no8 hx h44

/-- **Single hub.** With no `C₄` and no `C₈`, the hub has eccentricity four and the order is at
most `42`: orders `44` and `43` are `SingleHub44.false_of_44` and `SingleHub43.false_of_43`. -/
theorem card_le_42_of_single_hub (hdiam : DiamLE G 4) {h : V} (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) : (∃ x, G.dist h x = 4) ∧ Fintype.card V ≤ 42 := by
  obtain ⟨hx, hle⟩ := card_le_43_of_single_hub hdiam hdeg hcub no4 no8
  refine ⟨hx, ?_⟩
  by_contra hn
  have h43 : Fintype.card V = 43 := by omega
  exact SingleHub43.false_of_43 hdiam hdeg hcub no4 no8 hx h43

/-- **Single hub.** With no `C₄` and no `C₈`, the hub has eccentricity four and the order is at
most `41`: orders `44`, `43` and `42` are `SingleHub44.false_of_44`, `SingleHub43.false_of_43`
and `SingleHub42.false_of_42`. -/
theorem card_le_41_of_single_hub (hdiam : DiamLE G 4) {h : V} (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) : (∃ x, G.dist h x = 4) ∧ Fintype.card V ≤ 41 := by
  obtain ⟨hx, hle⟩ := card_le_42_of_single_hub hdiam hdeg hcub no4 no8
  refine ⟨hx, ?_⟩
  by_contra hn
  have h42 : Fintype.card V = 42 := by omega
  exact SingleHub42.false_of_42 hdiam hdeg hcub no4 no8 hx h42

/-- **Single hub.** With no `C₄` and no `C₈`, the hub has eccentricity four and the order is at
most `40`: orders `44`, `43`, `42` and `41` are `SingleHub44.false_of_44`,
`SingleHub43.false_of_43`, `SingleHub42.false_of_42` and `SingleHub41.false_of_41`. -/
theorem card_le_40_of_single_hub (hdiam : DiamLE G 4) {h : V} (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) : (∃ x, G.dist h x = 4) ∧ Fintype.card V ≤ 40 := by
  obtain ⟨hx, hle⟩ := card_le_41_of_single_hub hdiam hdeg hcub no4 no8
  refine ⟨hx, ?_⟩
  by_contra hn
  have h41 : Fintype.card V = 41 := by omega
  exact SingleHub41.false_of_41 hdiam hdeg hcub no4 no8 hx h41

/-- **Single hub, order > 40 (unconditional).** Every single-hub graph of diameter at most four
and order greater than `40` contains a `C₄` or a `C₈`. -/
theorem singleHub_four_or_eight_of_gt_40 (hdiam : DiamLE G 4) {h : V} (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (h40 : 40 < Fintype.card V) :
    HasCycleOfLength G 4 ∨ HasCycleOfLength G 8 := by
  by_contra hc
  rw [not_or] at hc
  have := (card_le_40_of_single_hub hdiam hdeg hcub hc.1 hc.2).2
  omega

/-- **Two nonadjacent degree-four hubs.** With no `C₄` and no `C₈`, the order is at most
`44`. -/
theorem card_le_44_of_two_degree_four (hdiam : DiamLE G 4) {h k : V} (hk : h ≠ k)
    (dh : G.degree h = 4) (dk : G.degree k = 4) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (nadj : ¬G.Adj h k) (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) :
    Fintype.card V ≤ 44 := by
  have hn := card_le_48_of_two_degree_four hdiam hk dh dk hcub
  have hpar := card_even_of_two_degree_four hk dh dk hcub
  have n48 : Fintype.card V ≠ 48 := fun e =>
    false_of_top_order hdiam hk (by omega) (by omega) (by omega) hcub (by omega)
  have n46 : Fintype.card V ≠ 46 :=
    TwoDegreeFour46.false_of_46 hdiam hk dh dk hcub nadj no4 no8
  omega

/-- **Two nonadjacent degree-four hubs.** With no `C₄` and no `C₈`, the order is at most `42`:
it is even, at most `44` (`card_le_44_of_two_degree_four`) and not `44`
(`TwoDegreeFour44.false_of_44`). -/
theorem card_le_42_of_two_degree_four (hdiam : DiamLE G 4) {h k : V} (hk : h ≠ k)
    (dh : G.degree h = 4) (dk : G.degree k = 4) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (nadj : ¬G.Adj h k) (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) :
    Fintype.card V ≤ 42 := by
  have hn := card_le_44_of_two_degree_four hdiam hk dh dk hcub nadj no4 no8
  have hpar := card_even_of_two_degree_four hk dh dk hcub
  have n44 : Fintype.card V ≠ 44 :=
    TwoDegreeFour44.false_of_44 hdiam hk dh dk hcub nadj no4 no8
  omega

/-- **Two nonadjacent degree-four hubs.** With no `C₄` and no `C₈`, the order is at most `40`:
it is even, at most `42` (`card_le_42_of_two_degree_four`) and not `42`
(`TwoDegreeFour42.false_of_42`). -/
theorem card_le_40_of_two_degree_four (hdiam : DiamLE G 4) {h k : V} (hk : h ≠ k)
    (dh : G.degree h = 4) (dk : G.degree k = 4) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (nadj : ¬G.Adj h k) (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) :
    Fintype.card V ≤ 40 := by
  have hn := card_le_42_of_two_degree_four hdiam hk dh dk hcub nadj no4 no8
  have hpar := card_even_of_two_degree_four hk dh dk hcub
  have n42 : Fintype.card V ≠ 42 :=
    TwoDegreeFour42.false_of_42 hdiam hk dh dk hcub nadj no4 no8
  omega

/-- **Two nonadjacent degree-four hubs, order > 40 (unconditional).** Every such graph of
diameter at most four and order greater than `40` contains a `C₄` or a `C₈`. -/
theorem twoDegreeFour_four_or_eight_of_gt_40 (hdiam : DiamLE G 4) {h k : V} (hk : h ≠ k)
    (dh : G.degree h = 4) (dk : G.degree k = 4) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (nadj : ¬G.Adj h k) (h40 : 40 < Fintype.card V) :
    HasCycleOfLength G 4 ∨ HasCycleOfLength G 8 := by
  by_contra hc
  rw [not_or] at hc
  have := card_le_40_of_two_degree_four hdiam hk dh dk hcub nadj hc.1 hc.2
  omega

/-- **Mixed hubs.** With no `C₈`, the order is at most `45`. -/
theorem card_le_45_of_mixed (hdiam : DiamLE G 4) {h k : V} (dh : G.degree h = 4)
    (dk : G.degree k = 5) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (no8 : ¬HasCycleOfLength G 8) : Fintype.card V ≤ 45 := by
  have hk : h ≠ k := by rintro rfl; omega
  have hn := card_le_49_of_mixed hdiam dh dk hcub
  have hpar := card_odd_of_mixed dh dk hcub
  have n49 : Fintype.card V ≠ 49 := fun e =>
    false_of_top_order hdiam hk (by omega) (by omega) (by omega) hcub (by omega)
  have n47 : Fintype.card V ≠ 47 := false_of_mixed_47 hdiam dh dk hcub no8
  omega

/-- **Mixed hubs.** With no `C₄` and no `C₈`, the order is at most `43`: it is odd, at most `45`
(`card_le_45_of_mixed`) and not `45` (`MixedHub45.false_of_45`). -/
theorem card_le_43_of_mixed (hdiam : DiamLE G 4) {h k : V} (dh : G.degree h = 4)
    (dk : G.degree k = 5) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) : Fintype.card V ≤ 43 := by
  have hn := card_le_45_of_mixed hdiam dh dk hcub no8
  have hpar := card_odd_of_mixed dh dk hcub
  have n45 : Fintype.card V ≠ 45 := MixedHub45.false_of_45 hdiam dh dk hcub no4 no8
  omega

/-- **Mixed hubs.** With no `C₄` and no `C₈`, the order is at most `41`: it is odd, at most `43`
(`card_le_43_of_mixed`) and not `43` (`MixedHub43.false_of_43`). -/
theorem card_le_41_of_mixed (hdiam : DiamLE G 4) {h k : V} (dh : G.degree h = 4)
    (dk : G.degree k = 5) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) : Fintype.card V ≤ 41 := by
  have hn := card_le_43_of_mixed hdiam dh dk hcub no4 no8
  have hpar := card_odd_of_mixed dh dk hcub
  have n43 : Fintype.card V ≠ 43 := MixedHub43.false_of_43 hdiam dh dk hcub no4 no8
  omega

/-- **Mixed hubs.** With no `C₄` and no `C₈`, the order is at most `40`: it is odd, at most `41`
(`card_le_41_of_mixed`) and not `41` (`MixedHub41.false_of_41`). -/
theorem card_le_40_of_mixed (hdiam : DiamLE G 4) {h k : V} (dh : G.degree h = 4)
    (dk : G.degree k = 5) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) : Fintype.card V ≤ 40 := by
  have hn := card_le_41_of_mixed hdiam dh dk hcub no4 no8
  have n41 : Fintype.card V ≠ 41 := fun e =>
    MixedHub41.false_of_41 e hdiam dh dk hcub no4 no8
  omega

/-- **Mixed hubs, order > 40 (unconditional).** Every mixed-hub graph of diameter at most four
and order greater than `40` contains a `C₄` or a `C₈`. -/
theorem mixedHub_four_or_eight_of_gt_40 (hdiam : DiamLE G 4) {h k : V} (dh : G.degree h = 4)
    (dk : G.degree k = 5) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (h40 : 40 < Fintype.card V) : HasCycleOfLength G 4 ∨ HasCycleOfLength G 8 := by
  by_contra hc
  rw [not_or] at hc
  have := card_le_40_of_mixed hdiam dh dk hcub hc.1 hc.2
  omega

end Bounds

/-! ### The gap propositions from their residual parts -/

/-- `SingleHubResidualGap` (orders `41`–`44`) implies `SingleHubGap` (orders `41`–`46`). -/
theorem singleHubGap_of_residual (gap : SingleHubResidualGap.{u}) : SingleHubGap.{u} := by
  intro V _ G _ h hdiam hdeg hcub hx h41 _
  by_contra hc
  rw [not_or] at hc
  have hn := (card_le_44_of_single_hub hdiam hdeg hcub hc.1 hc.2).2
  exact hc.1 ((gap V G h hdiam hdeg hcub hx h41 hn).resolve_right hc.2)

/-- `SingleHubResidualGap43` (orders `41`–`43`) implies `SingleHubResidualGap` (orders
`41`–`44`): order `44` is `SingleHub44.false_of_44`. -/
theorem singleHubResidualGap_of_43 (gap : SingleHubResidualGap43.{u}) :
    SingleHubResidualGap.{u} := by
  intro V _ G _ h hdiam hdeg hcub hx h41 hle
  by_cases hn : Fintype.card V = 44
  · by_contra hc
    exact SingleHub44.false_of_44 hdiam hdeg hcub (fun c => hc (Or.inl c))
      (fun c => hc (Or.inr c)) hx hn
  · exact gap V G h hdiam hdeg hcub hx h41 (by omega)

/-- `SingleHubResidualGap42` (orders `41`–`42`) implies `SingleHubResidualGap43` (orders
`41`–`43`): order `43` is `SingleHub43.false_of_43`. -/
theorem singleHubResidualGap_of_42 (gap : SingleHubResidualGap42.{u}) :
    SingleHubResidualGap43.{u} := by
  intro V _ G _ h hdiam hdeg hcub hx h41 hle
  by_cases hn : Fintype.card V = 43
  · by_contra hc
    exact SingleHub43.false_of_43 hdiam hdeg hcub (fun c => hc (Or.inl c))
      (fun c => hc (Or.inr c)) hx hn
  · exact gap V G h hdiam hdeg hcub hx h41 (by omega)

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **At order 42, no far vertex lies on a `C₆`.** Such a vertex would have two parents in
layer three (`SingleHubHex42.hasCycleOfLengthThrough_six_of_surplus`), which
`SingleHubHex42.false_of_42` rules out. -/
theorem no_far_c6_of_42 (hn : Fintype.card V = 42) (hdiam : DiamLE G 4) {h : V}
    (hdeg : 3 < G.degree h) (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) {x : V} (hx : G.dist h x = 4) :
    ¬HasCycleOfLengthThrough G x 6 := by
  intro hc6
  have C : SingleHubCore.Core G h := ⟨hdiam, hdeg, hcub, no4, no8⟩
  exact SingleHubHex42.false_of_42 hn hdiam hdeg hcub no4 no8 hx
    (SingleHubHex42.surplus_of_c6 C (by omega) hx hc6)

/-- `SingleHubResidualGap42NoFarC6` (orders `41`–`42`, no far vertex on a `C₆` at order `42`)
implies `SingleHubResidualGap42` (orders `41`–`42`). -/
theorem singleHubResidualGap_of_no_far_c6 (gap : SingleHubResidualGap42NoFarC6.{u}) :
    SingleHubResidualGap42.{u} := by
  intro V _ G _ h hdiam hdeg hcub hx h41 hle
  by_contra hc
  rw [not_or] at hc
  have hno : Fintype.card V = 42 → ∀ x, G.dist h x = 4 → ¬HasCycleOfLengthThrough G x 6 := by
    intro h42 x' hx'
    exact no_far_c6_of_42 h42 hdiam hdeg hcub hc.1 hc.2 hx'
  exact (gap V G h hdiam hdeg hcub hx hno h41 hle).elim hc.1 hc.2

/-- `TwoDegreeFourResidualGap` (orders `42, 44`) implies `TwoDegreeFourGap` (orders
`42, 44, 46, 48`). -/
theorem twoDegreeFourGap_of_residual (gap : TwoDegreeFourResidualGap.{u}) :
    TwoDegreeFourGap.{u} := by
  intro V _ G _ h k hdiam hk dh dk hcub nadj hn
  by_contra hc
  have hle := card_le_44_of_two_degree_four hdiam hk dh dk hcub nadj
    (fun c => hc c.hasDyadicCycle_of_four) (fun c => hc c.hasDyadicCycle_of_eight)
  exact hc (gap V G h k hdiam hk dh dk hcub nadj (by omega))

/-- `TwoDegreeFourResidualGap42` (order `42`) implies `TwoDegreeFourResidualGap` (orders
`42, 44`): order `44` is `TwoDegreeFour44.false_of_44`. -/
theorem twoDegreeFourResidualGap_of_42 (gap : TwoDegreeFourResidualGap42.{u}) :
    TwoDegreeFourResidualGap.{u} := by
  intro V _ G _ h k hdiam hk dh dk hcub nadj hn
  rcases hn with hn | hn
  · exact gap V G h k hdiam hk dh dk hcub nadj hn
  · by_contra hc
    exact TwoDegreeFour44.false_of_44 hdiam hk dh dk hcub nadj
      (fun c => hc c.hasDyadicCycle_of_four) (fun c => hc c.hasDyadicCycle_of_eight) hn

/-- `MixedHubResidualGap` (orders `41, 43, 45`) implies `MixedHubGap` (orders
`41, 43, 45, 47, 49`). -/
theorem mixedHubGap_of_residual (gap : MixedHubResidualGap.{u}) : MixedHubGap.{u} := by
  intro V _ G _ h k hdiam dh dk hcub hn
  by_contra hc
  have hle := card_le_45_of_mixed hdiam dh dk hcub (fun c => hc (Or.inr c))
  exact hc (gap V G h k hdiam dh dk hcub (by omega))

/-- `MixedHubResidualGap43` (orders `41, 43`) implies `MixedHubResidualGap` (orders `41, 43, 45`):
order `45` is `MixedHub45.false_of_45`. -/
theorem mixedHubResidualGap_of_43 (gap : MixedHubResidualGap43.{u}) : MixedHubResidualGap.{u} := by
  intro V _ G _ h k hdiam dh dk hcub hn
  rcases hn with hn | hn | hn
  · exact gap V G h k hdiam dh dk hcub (Or.inl hn)
  · exact gap V G h k hdiam dh dk hcub (Or.inr hn)
  · by_contra hc
    exact MixedHub45.false_of_45 hdiam dh dk hcub (fun c => hc (Or.inl c))
      (fun c => hc (Or.inr c)) hn

/-- `MixedHubResidualGap41` (order `41`) implies `MixedHubResidualGap43` (orders `41, 43`):
order `43` is `MixedHub43.false_of_43`. -/
theorem mixedHubResidualGap43_of_41 (gap : MixedHubResidualGap41.{u}) :
    MixedHubResidualGap43.{u} := by
  intro V _ G _ h k hdiam dh dk hcub hn
  rcases hn with hn | hn
  · exact gap V G h k hdiam dh dk hcub hn
  · by_contra hc
    exact MixedHub43.false_of_43 hdiam dh dk hcub (fun c => hc (Or.inl c))
      (fun c => hc (Or.inr c)) hn

/-- `MixedHubResidualGap41` (order `41`) implies `MixedHubResidualGap` (orders `41, 43, 45`):
orders `43` and `45` are `MixedHub43.false_of_43` and `MixedHub45.false_of_45`. -/
theorem mixedHubResidualGap_of_41 (gap : MixedHubResidualGap41.{u}) : MixedHubResidualGap.{u} :=
  mixedHubResidualGap_of_43 (mixedHubResidualGap43_of_41 gap)

/-! ### The headline theorems from Theorem 5.1 and the residual cases -/

/-- **Single hub.** `SingleHubSmall` and `SingleHubResidualGap` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_small_residual (small : SingleHubSmall.{u})
    (gap : SingleHubResidualGap.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_small small (singleHubGap_of_residual gap)

/-- **Single hub.** Theorem 5.1(1) and `SingleHubResidualGap` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_residual (dd : DucoffeDumitruOrder40.{u})
    (gap : SingleHubResidualGap.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of dd (singleHubGap_of_residual gap)

/-- **Single hub.** `SingleHubSmall` and `SingleHubResidualGap43` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_small_residual43 (small : SingleHubSmall.{u})
    (gap : SingleHubResidualGap43.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_small_residual small (singleHubResidualGap_of_43 gap)

/-- **Single hub.** Theorem 5.1(1) and `SingleHubResidualGap43` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_residual43 (dd : DucoffeDumitruOrder40.{u})
    (gap : SingleHubResidualGap43.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_residual dd (singleHubResidualGap_of_43 gap)

/-- **Single hub.** `SingleHubSmall` and `SingleHubResidualGap42` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_small_residual42 (small : SingleHubSmall.{u})
    (gap : SingleHubResidualGap42.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_small_residual43 small (singleHubResidualGap_of_42 gap)

/-- **Single hub.** Theorem 5.1(1) and `SingleHubResidualGap42` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_residual42 (dd : DucoffeDumitruOrder40.{u})
    (gap : SingleHubResidualGap42.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_residual43 dd (singleHubResidualGap_of_42 gap)

/-- **Single hub.** `SingleHubSmall` and `SingleHubResidualGap42NoFarC6` imply
`SingleHubTheorem`. -/
theorem singleHubTheorem_of_small_no_far_c6 (small : SingleHubSmall.{u})
    (gap : SingleHubResidualGap42NoFarC6.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_small_residual42 small (singleHubResidualGap_of_no_far_c6 gap)

/-- **Single hub.** Theorem 5.1(1) and `SingleHubResidualGap42NoFarC6` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_no_far_c6 (dd : DucoffeDumitruOrder40.{u})
    (gap : SingleHubResidualGap42NoFarC6.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_residual42 dd (singleHubResidualGap_of_no_far_c6 gap)

/-- **At order 42, every far root has an edge inside its layer three and at most two vertices
of layer four with two parents** (`SingleHubRim`). -/
theorem horiz_three_of_42 (hn : Fintype.card V = 42) (hdiam : DiamLE G 4) {h : V}
    (hdeg : 3 < G.degree h) (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) {x : V} (hx : G.dist h x = 4) :
    2 ≤ horiz G x 3 ∧ surplus G x 4 ≤ 2 := by
  have C : SingleHubCore.Core G h := ⟨hdiam, hdeg, hcub, no4, no8⟩
  have hno6 : ∀ x', G.dist h x' = 4 → ¬HasCycleOfLengthThrough G x' 6 :=
    fun x' hx' => no_far_c6_of_42 hn hdiam hdeg hcub no4 no8 hx'
  exact ⟨SingleHubRim.two_le_horiz_of_42 C hn hno6 hx,
    SingleHubRim.surplus_four_le_two C (by omega) hno6 hx⟩

/-- `SingleHubResidualGap42Horiz` (orders `41`–`42`, no far `C₆` and an edge inside layer three
of every far root at order `42`) implies `SingleHubResidualGap42NoFarC6`. -/
theorem singleHubResidualGap_no_far_c6_of_horiz (gap : SingleHubResidualGap42Horiz.{u}) :
    SingleHubResidualGap42NoFarC6.{u} := by
  intro V _ G _ h hdiam hdeg hcub hx hno6 h41 hle
  by_cases h42 : Fintype.card V = 42
  · by_cases hc4 : HasCycleOfLength G 4
    · exact Or.inl hc4
    by_cases hc8 : HasCycleOfLength G 8
    · exact Or.inr hc8
    exact gap V G h hdiam hdeg hcub hx hno6
      (fun h42' x' hx' => (horiz_three_of_42 h42' hdiam hdeg hcub hc4 hc8 hx').1) h41 hle
  · have hh3 : Fintype.card V = 42 → ∀ x', G.dist h x' = 4 → 2 ≤ horiz G x' 3 :=
      fun h42' => absurd h42' h42
    exact gap V G h hdiam hdeg hcub hx hno6 hh3 h41 hle

/-- **Single hub.** `SingleHubSmall` and `SingleHubResidualGap42Horiz` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_small_horiz (small : SingleHubSmall.{u})
    (gap : SingleHubResidualGap42Horiz.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_small_no_far_c6 small (singleHubResidualGap_no_far_c6_of_horiz gap)

/-- **Single hub.** Theorem 5.1(1) and `SingleHubResidualGap42Horiz` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_horiz (dd : DucoffeDumitruOrder40.{u})
    (gap : SingleHubResidualGap42Horiz.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_no_far_c6 dd (singleHubResidualGap_no_far_c6_of_horiz gap)

/-- `SingleHubResidualGap41` (order `41`) implies `SingleHubResidualGap42Horiz` (orders `41`–`42`,
no far `C₆` and an edge inside layer three at order `42`): order `42` is
`SingleHub42.false_of_42`. -/
theorem singleHubResidualGap_horiz_of_41 (gap : SingleHubResidualGap41.{u}) :
    SingleHubResidualGap42Horiz.{u} := by
  intro V _ G _ h hdiam hdeg hcub hx _ _ h41 hle
  by_cases hn : Fintype.card V = 42
  · by_contra hc
    exact SingleHub42.false_of_42 hdiam hdeg hcub (fun c => hc (Or.inl c))
      (fun c => hc (Or.inr c)) hx hn
  · exact gap V G h hdiam hdeg hcub hx (by omega)

/-- `SingleHubResidualGap41` (order `41`) implies `SingleHubResidualGap42` (orders `41`–`42`):
order `42` is `SingleHub42.false_of_42`. -/
theorem singleHubResidualGap_of_41 (gap : SingleHubResidualGap41.{u}) :
    SingleHubResidualGap42.{u} :=
  singleHubResidualGap_of_no_far_c6
    (singleHubResidualGap_no_far_c6_of_horiz (singleHubResidualGap_horiz_of_41 gap))

/-- **Single hub.** `SingleHubSmall` and `SingleHubResidualGap41` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_small_residual41 (small : SingleHubSmall.{u})
    (gap : SingleHubResidualGap41.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_small_horiz small (singleHubResidualGap_horiz_of_41 gap)

/-- **Single hub.** Theorem 5.1(1) and `SingleHubResidualGap41` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_residual41 (dd : DucoffeDumitruOrder40.{u})
    (gap : SingleHubResidualGap41.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_horiz dd (singleHubResidualGap_horiz_of_41 gap)

/-- **Single hub, order 41 (proved).** `SingleHub41.false_of_41` discharges
`SingleHubResidualGap41` unconditionally. -/
theorem singleHubResidualGap41 : SingleHubResidualGap41.{u} := by
  intro V _ G _ h hdiam hdeg hcub hx hn
  by_contra hc
  exact SingleHub41.false_of_41 hdiam hdeg hcub (fun c => hc (Or.inl c))
    (fun c => hc (Or.inr c)) hx hn

/-- **Single hub, orders 41–44 (proved).** Discharges `SingleHubResidualGap` unconditionally. -/
theorem singleHubResidualGap : SingleHubResidualGap.{u} :=
  singleHubResidualGap_of_43
    (singleHubResidualGap_of_42 (singleHubResidualGap_of_41 singleHubResidualGap41))

/-- **Single hub, orders 41–46 (proved).** Discharges `SingleHubGap` unconditionally. -/
theorem singleHubGap : SingleHubGap.{u} :=
  singleHubGap_of_residual singleHubResidualGap

/-- **Single hub.** `SingleHubSmall` alone implies `SingleHubTheorem`. -/
theorem singleHubTheorem_of_singleHubSmall (small : SingleHubSmall.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_small small singleHubGap

/-- **Single hub.** Theorem 5.1(1) alone implies `SingleHubTheorem`. -/
theorem singleHubTheorem_of_dd (dd : DucoffeDumitruOrder40.{u}) : SingleHubTheorem.{u} :=
  singleHubTheorem_of dd singleHubGap

/-- **Two degree-four hubs.** `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent` and
`TwoDegreeFourResidualGap` imply `TwoDegreeFourTheorem`. -/
theorem twoDegreeFourTheorem_of_small_residual (small : TwoDegreeFourSmall.{u})
    (adj : TwoDegreeFourAdjacent.{u}) (gap : TwoDegreeFourResidualGap.{u}) :
    TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of_small small adj (twoDegreeFourGap_of_residual gap)

/-- **Two degree-four hubs.** Theorem 5.1(1), Theorem 5.1(3) and `TwoDegreeFourResidualGap`
imply `TwoDegreeFourTheorem`. -/
theorem twoDegreeFourTheorem_of_residual (dd40 : DucoffeDumitruOrder40.{u})
    (dd48 : DucoffeDumitruCubic48.{u}) (gap : TwoDegreeFourResidualGap.{u}) :
    TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of dd40 dd48 (twoDegreeFourGap_of_residual gap)

/-- **Two degree-four hubs.** `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent` and
`TwoDegreeFourResidualGap42` imply `TwoDegreeFourTheorem`. -/
theorem twoDegreeFourTheorem_of_small_residual42 (small : TwoDegreeFourSmall.{u})
    (adj : TwoDegreeFourAdjacent.{u}) (gap : TwoDegreeFourResidualGap42.{u}) :
    TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of_small_residual small adj (twoDegreeFourResidualGap_of_42 gap)

/-- **Two degree-four hubs.** Theorem 5.1(1), Theorem 5.1(3) and `TwoDegreeFourResidualGap42`
imply `TwoDegreeFourTheorem`. -/
theorem twoDegreeFourTheorem_of_residual42 (dd40 : DucoffeDumitruOrder40.{u})
    (dd48 : DucoffeDumitruCubic48.{u}) (gap : TwoDegreeFourResidualGap42.{u}) :
    TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of_residual dd40 dd48 (twoDegreeFourResidualGap_of_42 gap)

/-- **Two nonadjacent degree-four hubs, order 42 (proved).** `TwoDegreeFour42.false_of_42`
discharges `TwoDegreeFourResidualGap42` unconditionally. -/
theorem twoDegreeFourResidualGap42 : TwoDegreeFourResidualGap42.{u} := by
  intro V _ G _ h k hdiam hk dh dk hcub nadj hn
  by_contra hc
  exact TwoDegreeFour42.false_of_42 hdiam hk dh dk hcub nadj
    (fun c => hc c.hasDyadicCycle_of_four) (fun c => hc c.hasDyadicCycle_of_eight) hn

/-- **Two nonadjacent degree-four hubs, orders 42 and 44 (proved).** Discharges
`TwoDegreeFourResidualGap` unconditionally. -/
theorem twoDegreeFourResidualGap : TwoDegreeFourResidualGap.{u} :=
  twoDegreeFourResidualGap_of_42 twoDegreeFourResidualGap42

/-- **Two nonadjacent degree-four hubs, orders 42, 44, 46, 48 (proved).** Discharges
`TwoDegreeFourGap` unconditionally. -/
theorem twoDegreeFourGap : TwoDegreeFourGap.{u} :=
  twoDegreeFourGap_of_residual twoDegreeFourResidualGap

/-- **Two degree-four hubs.** `TwoDegreeFourSmall` and `TwoDegreeFourAdjacent` alone imply
`TwoDegreeFourTheorem`. -/
theorem twoDegreeFourTheorem_of_small_adj (small : TwoDegreeFourSmall.{u})
    (adj : TwoDegreeFourAdjacent.{u}) : TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of_small small adj twoDegreeFourGap

/-- **Two degree-four hubs.** Theorem 5.1(1) and Theorem 5.1(3) alone imply
`TwoDegreeFourTheorem`. -/
theorem twoDegreeFourTheorem_of_dd (dd40 : DucoffeDumitruOrder40.{u})
    (dd48 : DucoffeDumitruCubic48.{u}) : TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of dd40 dd48 twoDegreeFourGap

/-- **Mixed hubs.** `MixedHubSmall` and `MixedHubResidualGap` imply `MixedHubTheorem`. -/
theorem mixedHubTheorem_of_small_residual (small : MixedHubSmall.{u})
    (gap : MixedHubResidualGap.{u}) : MixedHubTheorem.{u} :=
  mixedHubTheorem_of_small small (mixedHubGap_of_residual gap)

/-- **Mixed hubs.** Theorem 5.1(1) and `MixedHubResidualGap` imply `MixedHubTheorem`. -/
theorem mixedHubTheorem_of_residual (dd : DucoffeDumitruOrder40.{u})
    (gap : MixedHubResidualGap.{u}) : MixedHubTheorem.{u} :=
  mixedHubTheorem_of dd (mixedHubGap_of_residual gap)

/-- **Mixed hubs.** `MixedHubSmall` and `MixedHubResidualGap43` imply `MixedHubTheorem`. -/
theorem mixedHubTheorem_of_small_residual43 (small : MixedHubSmall.{u})
    (gap : MixedHubResidualGap43.{u}) : MixedHubTheorem.{u} :=
  mixedHubTheorem_of_small_residual small (mixedHubResidualGap_of_43 gap)

/-- **Mixed hubs.** Theorem 5.1(1) and `MixedHubResidualGap43` imply `MixedHubTheorem`. -/
theorem mixedHubTheorem_of_residual43 (dd : DucoffeDumitruOrder40.{u})
    (gap : MixedHubResidualGap43.{u}) : MixedHubTheorem.{u} :=
  mixedHubTheorem_of_residual dd (mixedHubResidualGap_of_43 gap)

/-- **Mixed hubs.** `MixedHubSmall` and `MixedHubResidualGap41` imply `MixedHubTheorem`. -/
theorem mixedHubTheorem_of_small_residual41 (small : MixedHubSmall.{u})
    (gap : MixedHubResidualGap41.{u}) : MixedHubTheorem.{u} :=
  mixedHubTheorem_of_small_residual43 small (mixedHubResidualGap43_of_41 gap)

/-- **Mixed hubs.** Theorem 5.1(1) and `MixedHubResidualGap41` imply `MixedHubTheorem`. -/
theorem mixedHubTheorem_of_residual41 (dd : DucoffeDumitruOrder40.{u})
    (gap : MixedHubResidualGap41.{u}) : MixedHubTheorem.{u} :=
  mixedHubTheorem_of_residual43 dd (mixedHubResidualGap43_of_41 gap)

/-- **Mixed hubs, order 41 (proved).** `MixedHub41.false_of_41` discharges
`MixedHubResidualGap41` unconditionally. -/
theorem mixedHubResidualGap41 : MixedHubResidualGap41.{u} := by
  intro V _ G _ h k hdiam dh dk hcub hn
  by_contra hc
  exact MixedHub41.false_of_41 hn hdiam dh dk hcub (fun c => hc (Or.inl c))
    (fun c => hc (Or.inr c))

/-- **Mixed hubs, orders 41 and 43 (proved).** Discharges `MixedHubResidualGap43`
unconditionally. -/
theorem mixedHubResidualGap43 : MixedHubResidualGap43.{u} :=
  mixedHubResidualGap43_of_41 mixedHubResidualGap41

/-- **Mixed hubs, orders 41, 43, 45 (proved).** Discharges `MixedHubResidualGap`
unconditionally. -/
theorem mixedHubResidualGap : MixedHubResidualGap.{u} :=
  mixedHubResidualGap_of_41 mixedHubResidualGap41

/-- **Mixed hubs, orders 41, 43, 45, 47, 49 (proved).** Discharges `MixedHubGap`
unconditionally. -/
theorem mixedHubGap : MixedHubGap.{u} :=
  mixedHubGap_of_residual mixedHubResidualGap

/-- **Mixed hubs.** `MixedHubSmall` alone implies `MixedHubTheorem`. -/
theorem mixedHubTheorem_of_mixedHubSmall (small : MixedHubSmall.{u}) : MixedHubTheorem.{u} :=
  mixedHubTheorem_of_small small mixedHubGap

/-- **Mixed hubs.** Theorem 5.1(1) alone implies `MixedHubTheorem`. -/
theorem mixedHubTheorem_of_dd (dd : DucoffeDumitruOrder40.{u}) : MixedHubTheorem.{u} :=
  mixedHubTheorem_of dd mixedHubGap

/-! ### Adjacent degree-four hubs at orders `> 40` and elimination of `DucoffeDumitruCubic48` -/

/-- **Two degree-four hubs (adjacent or nonadjacent): order at most `40` without `C₄` or `C₈`.** -/
theorem card_le_40_of_two_degree_four_all (hdiam : DiamLE G 4) {h k : V} (hk : h ≠ k)
    (dh : G.degree h = 4) (dk : G.degree k = 4) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) :
    Fintype.card V ≤ 40 := by
  by_cases hadj : G.Adj h k
  · exact TwoDegreeFourAdj.card_le_40_of_two_degree_four_adj hdiam hk dh dk hcub hadj no4 no8
  · exact card_le_40_of_two_degree_four hdiam hk dh dk hcub hadj no4 no8

/-- **Two degree-four hubs (adjacent or nonadjacent), order `> 40` (unconditional).** Every
finite connected simple graph of diameter at most four and order greater than `40` with two
degree-four hubs (adjacent or nonadjacent) and all other vertices cubic contains a `C₄` or
a `C₈`. -/
theorem twoDegreeFour_four_or_eight_of_gt_40_all (hdiam : DiamLE G 4) {h k : V} (hk : h ≠ k)
    (dh : G.degree h = 4) (dk : G.degree k = 4) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (h40 : 40 < Fintype.card V) : HasCycleOfLength G 4 ∨ HasCycleOfLength G 8 := by
  by_contra hc
  rw [not_or] at hc
  have := card_le_40_of_two_degree_four_all hdiam hk dh dk hcub hc.1 hc.2
  omega

/-- **Adjacent degree-four hubs from `DucoffeDumitruOrder40` alone.** Eliminates
`DucoffeDumitruCubic48` (Theorem 5.1(3)) from `TwoDegreeFourAdjacent`: orders `> 40` force a `C₄`
or a `C₈` (`TwoDegreeFourAdj`), while orders `≤ 40` fall under `DucoffeDumitruOrder40`. -/
theorem twoDegreeFourAdjacent_of_dd40 (dd40 : DucoffeDumitruOrder40.{u}) :
    TwoDegreeFourAdjacent.{u} := by
  intro V _ G _ h k hdiam hk dh dk hcub hadj
  by_cases h40 : Fintype.card V ≤ 40
  · have : Nonempty V := ⟨h⟩
    exact dd40 V G (min_degree_of_two_hubs (by omega) (by omega) hcub) h40
  · rcases TwoDegreeFourAdj.twoDegreeFour_four_or_eight_of_gt_40_adj hdiam hk dh dk hcub hadj
        (by omega) with c4 | c8
    · exact c4.hasDyadicCycle_of_four
    · exact c8.hasDyadicCycle_of_eight

/-- **Two degree-four hubs from `DucoffeDumitruOrder40` alone.** Eliminates
`DucoffeDumitruCubic48` (Theorem 5.1(3)) from `TwoDegreeFourTheorem`. -/
theorem twoDegreeFourTheorem_of_dd40 (dd40 : DucoffeDumitruOrder40.{u}) :
    TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of_small_adj (twoDegreeFourSmall_of dd40)
    (twoDegreeFourAdjacent_of_dd40 dd40)

/-- **All three headline theorems from `DucoffeDumitruOrder40` (`n ≤ 40`) alone.** Every case of
order `> 40` across all three profiles — single hub, two degree-four hubs (adjacent or
nonadjacent), and mixed hubs — is proved unconditionally in Lean (`C₄` or `C₈`). -/
theorem allThreeTheorems_of_dd40 (dd40 : DucoffeDumitruOrder40.{u}) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  ⟨singleHubTheorem_of_dd dd40, twoDegreeFourTheorem_of_dd40 dd40, mixedHubTheorem_of_dd dd40⟩

/-! ### Tightened bounds (`S ≤ 38`, `M ≤ 39`) and Ducoffe–Dumitru minimal-counterexample residual -/

/-- **Single hub.** With no `C₄` and no `C₈`, the hub has eccentricity four and the order is at
most `39`: order `40` is `SingleHub40.false_of_40`. -/
theorem card_le_39_of_single_hub (hdiam : DiamLE G 4) {h : V} (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) : (∃ x, G.dist h x = 4) ∧ Fintype.card V ≤ 39 := by
  obtain ⟨hx, hle⟩ := card_le_40_of_single_hub hdiam hdeg hcub no4 no8
  refine ⟨hx, ?_⟩
  by_contra hn
  have h40 : Fintype.card V = 40 := by omega
  exact SingleHub40.false_of_40 hdiam hdeg hcub no4 no8 hx h40

/-- **Single hub.** With no `C₄` and no `C₈`, the hub has eccentricity four and the order is at
most `38`: orders `40` and `39` are `SingleHub40.false_of_40` and `SingleHub39.false_of_39`. -/
theorem card_le_38_of_single_hub (hdiam : DiamLE G 4) {h : V} (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) : (∃ x, G.dist h x = 4) ∧ Fintype.card V ≤ 38 := by
  obtain ⟨hx, hle⟩ := card_le_39_of_single_hub hdiam hdeg hcub no4 no8
  refine ⟨hx, ?_⟩
  by_contra hn
  have h39 : Fintype.card V = 39 := by omega
  exact SingleHub39.false_of_39 hdiam hdeg hcub no4 no8 hx h39

/-- **Single hub, order `> 38` (unconditional).** Every single-hub graph of diameter at most four
and order greater than `38` contains a `C₄` or a `C₈`. -/
theorem singleHub_four_or_eight_of_gt_38 (hdiam : DiamLE G 4) {h : V} (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (h38 : 38 < Fintype.card V) :
    HasCycleOfLength G 4 ∨ HasCycleOfLength G 8 := by
  by_contra hc
  rw [not_or] at hc
  have := (card_le_38_of_single_hub hdiam hdeg hcub hc.1 hc.2).2
  omega

/-- **Mixed hubs.** With no `C₄` and no `C₈`, the order is at most `39`: it is odd
(`card_odd_of_mixed`) and at most `40` (`card_le_40_of_mixed`). -/
theorem card_le_39_of_mixed (hdiam : DiamLE G 4) {h k : V} (dh : G.degree h = 4)
    (dk : G.degree k = 5) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) : Fintype.card V ≤ 39 := by
  have hn := card_le_40_of_mixed hdiam dh dk hcub no4 no8
  have hpar := card_odd_of_mixed dh dk hcub
  omega

/-- **Mixed hubs, order `> 39` (unconditional).** Every mixed-hub graph of diameter at most four
and order greater than `39` contains a `C₄` or a `C₈`. -/
theorem mixedHub_four_or_eight_of_gt_39 (hdiam : DiamLE G 4) {h k : V} (dh : G.degree h = 4)
    (dk : G.degree k = 5) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (h39 : 39 < Fintype.card V) : HasCycleOfLength G 4 ∨ HasCycleOfLength G 8 := by
  by_contra hc
  rw [not_or] at hc
  have := card_le_39_of_mixed hdiam dh dk hcub hc.1 hc.2
  omega

/-- **Single hub from minimal counterexamples on `16 ≤ n ≤ 38`.** Orders `≤ 15` are proved
unconditionally by `DucoffeDumitru.hasDyadicCycle_of_le_15` and orders `> 38` force a `C₄` or a
`C₈` unconditionally by `singleHub_four_or_eight_of_gt_38`. -/
theorem singleHubTheorem_of_ddMin38 (hDD : DucoffeDumitruMin 15 38) : SingleHubTheorem.{u} := by
  intro V _ G _ h hdiam hdeg hcub
  refine ⟨?_, fun h40 => singleHub_four_or_eight_of_gt_38 hdiam hdeg hcub (by omega)⟩
  by_cases h38 : Fintype.card V ≤ 38
  · have : Nonempty V := ⟨h⟩
    have hmin : ∀ v : V, 3 ≤ G.degree v := fun v => by
      by_cases hv : v = h
      · rw [hv]; omega
      · rw [hcub v hv]
    exact DucoffeDumitru.hasDyadicCycle_of_ddMin hDD hmin h38
  · exact hasDyadicCycle_of_four_or_eight
      (singleHub_four_or_eight_of_gt_38 hdiam hdeg hcub (by omega))

/-- **Mixed hubs from minimal counterexamples on `16 ≤ n ≤ 39`.** Orders `≤ 15` are proved
unconditionally by `DucoffeDumitru.hasDyadicCycle_of_le_15` and orders `> 39` force a `C₄` or a
`C₈` unconditionally by `mixedHub_four_or_eight_of_gt_39`. -/
theorem mixedHubTheorem_of_ddMin39 (hDD : DucoffeDumitruMin 15 39) : MixedHubTheorem.{u} := by
  intro V _ G _ h k hdiam dh dk hcub
  refine ⟨?_, fun h40 => mixedHub_four_or_eight_of_gt_39 hdiam dh dk hcub (by omega)⟩
  by_cases h39 : Fintype.card V ≤ 39
  · have : Nonempty V := ⟨h⟩
    exact DucoffeDumitru.hasDyadicCycle_of_ddMin hDD
      (min_degree_of_two_hubs (by omega) (by omega) hcub) h39
  · exact hasDyadicCycle_of_four_or_eight
      (mixedHub_four_or_eight_of_gt_39 hdiam dh dk hcub (by omega))

/-- **Two degree-four hubs from minimal counterexamples on `16 ≤ n ≤ 40`.** Orders `≤ 15` are
proved unconditionally by `DucoffeDumitru.hasDyadicCycle_of_le_15` and orders `> 40` (adjacent or
nonadjacent) force a `C₄` or a `C₈` unconditionally by
`twoDegreeFour_four_or_eight_of_gt_40_all`. -/
theorem twoDegreeFourTheorem_of_ddMin40 (hDD : DucoffeDumitruMin 15 40) :
    TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of_dd40 (DucoffeDumitru.ducoffeDumitruOrder40_of_min15 hDD)

/-- **All three headline theorems from minimal counterexamples on `16 ≤ n ≤ 40`** (tightening to
`16 ≤ n ≤ 38` for single hubs and `16 ≤ n ≤ 39` for mixed hubs). -/
theorem allThreeTheorems_of_ddMin40 (hDD : DucoffeDumitruMin 15 40) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  ⟨singleHubTheorem_of_ddMin38 (ducoffeDumitruMin_mono (by omega) hDD),
   twoDegreeFourTheorem_of_ddMin40 hDD,
   mixedHubTheorem_of_ddMin39 (ducoffeDumitruMin_mono (by omega) hDD)⟩

/-- **All three headline theorems from structurally reduced minimal counterexamples on
`16 ≤ n ≤ 40`.** Every candidate minimal counterexample automatically satisfies all Sections 2–3
and `n ≤ 15` constraints bundled in `DucoffeDumitru.IsReducedMinCounterexample`. -/
theorem allThreeTheorems_of_reduced
    (hRed : ∀ n, 15 < n → n ≤ 40 →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ¬DucoffeDumitru.IsReducedMinCounterexample G) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_ddMin40 fun n h15 h40 G _ hG => hRed n h15 h40 G hG.isReduced

/-! ### Orders through 17: residual lower end raised to `18` (tranche 10r) -/

/-- **Single hub from minimal counterexamples on `18 ≤ n ≤ 38`.** Orders `≤ 17` are proved
unconditionally (`DucoffeDumitru.hasDyadicCycle_of_le_17`) and orders `> 38` force a `C₄` or a `C₈`
unconditionally (`singleHub_four_or_eight_of_gt_38`). -/
theorem singleHubTheorem_of_ddMin17_38 (hDD : DucoffeDumitruMin 17 38) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_ddMin38 (DucoffeDumitru.ducoffeDumitruMin_15_of_17 hDD)

/-- **Mixed hubs from minimal counterexamples on `18 ≤ n ≤ 39`.** -/
theorem mixedHubTheorem_of_ddMin17_39 (hDD : DucoffeDumitruMin 17 39) : MixedHubTheorem.{u} :=
  mixedHubTheorem_of_ddMin39 (DucoffeDumitru.ducoffeDumitruMin_15_of_17 hDD)

/-- **Two degree-four hubs from minimal counterexamples on `18 ≤ n ≤ 40`.** -/
theorem twoDegreeFourTheorem_of_ddMin17_40 (hDD : DucoffeDumitruMin 17 40) :
    TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of_ddMin40 (DucoffeDumitru.ducoffeDumitruMin_15_of_17 hDD)

/-- **All three headline theorems from minimal counterexamples on `18 ≤ n ≤ 40`** (tightening to
`18 ≤ n ≤ 38` for single hubs and `18 ≤ n ≤ 39` for mixed hubs). -/
theorem allThreeTheorems_of_ddMin17_40 (hDD : DucoffeDumitruMin 17 40) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_ddMin40 (DucoffeDumitru.ducoffeDumitruMin_15_of_17 hDD)

/-- **All three headline theorems from the Ducoffe–Dumitru Table 1 search outcomes.** The only
hypotheses are the `SMSRefuted` zero-counts of Section 5 (`E₀` on each order `18 ≤ n ≤ 30`, `E₁` or
`E₂` on each order `31 ≤ n ≤ 40`); encoding soundness (`IsMinCounterexample.satE0/satE1/satE2`),
search completeness (`DucoffeDumitru.sms_complete`), Royle (`n ≤ 15`), and the cases
(`n ∈ {16, 17}`) are proved in Lean. -/
theorem allThreeTheorems_of_sms
    (hE0 : ∀ n, 17 < n → n ≤ 30 →
      DucoffeDumitru.SMSRefuted n (fun G _ => DucoffeDumitru.SatE0 G))
    (hE12 : ∀ n, 31 ≤ n → n ≤ 40 →
      DucoffeDumitru.SMSRefuted n (fun G _ => DucoffeDumitru.SatE1 G) ∨
        DucoffeDumitru.SMSRefuted n (fun G _ => DucoffeDumitru.SatE2 G)) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_ddMin17_40 (DucoffeDumitru.ducoffeDumitruMin_17_40_of_sms hE0 hE12)

/-! ### Residual after the padded order-26 certificates -/

theorem singleHubTheorem_of_ddMin26_38 (h : DucoffeDumitruMin 26 38) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_ddMin38 (DucoffeDumitru.ducoffeDumitruMin_15_of_26 h)

theorem mixedHubTheorem_of_ddMin26_39 (h : DucoffeDumitruMin 26 39) : MixedHubTheorem.{u} :=
  mixedHubTheorem_of_ddMin39 (DucoffeDumitru.ducoffeDumitruMin_15_of_26 h)

theorem twoDegreeFourTheorem_of_ddMin26_40 (h : DucoffeDumitruMin 26 40) :
    TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of_ddMin40 (DucoffeDumitru.ducoffeDumitruMin_15_of_26 h)

theorem allThreeTheorems_of_ddMin26_40 (h : DucoffeDumitruMin 26 40) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_ddMin40 (DucoffeDumitru.ducoffeDumitruMin_15_of_26 h)

theorem allThreeTheorems_of_reduced26
    (h : ∀ n, 26 < n → n ≤ 40 →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        ¬DucoffeDumitru.IsReducedMinCounterexample G) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_ddMin26_40 fun n h26 h40 G _ hG => h n h26 h40 G hG.isReduced

theorem allThreeTheorems_of_sms26
    (hE0 : ∀ n, 26 < n → n ≤ 30 →
      DucoffeDumitru.SMSRefuted n (fun G _ => DucoffeDumitru.SatE0 G))
    (hE12 : ∀ n, 31 ≤ n → n ≤ 40 →
      DucoffeDumitru.SMSRefuted n (fun G _ => DucoffeDumitru.SatE1 G) ∨
        DucoffeDumitru.SMSRefuted n (fun G _ => DucoffeDumitru.SatE2 G)) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_dd40 (DucoffeDumitru.theorem51_part1_of_sms26 hE0 hE12)

open DucoffeDumitru.TableOne in
/-- The concrete Table 1 CNFs and a closed search at each remaining order suffice.
A graph-level refutation can also enter through the equivalences in `Search`. -/
theorem allThreeTheorems_of_tableOne
    (hE0 : ∀ n, 26 < n → n ≤ 30 → Refutation (e0 n))
    (hE12 : ∀ n, 31 ≤ n → n ≤ 40 → Refutation (e1 n) ∨ Refutation (e2 n)) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_sms26 (fun n h hn => refutation_e0.mp (hE0 n h hn))
    (fun n h hn => (hE12 n h hn).imp refutation_e1.mp (refutation_e2 (by omega)).mp)

/-! ### Residual after the order-31 proof and the higher-degree searches -/

theorem singleHubTheorem_of_ddMin31_38 (h : DucoffeDumitruMin 31 38) : SingleHubTheorem.{u} :=
  singleHubTheorem_of_ddMin38 (DucoffeDumitru.ducoffeDumitruMin_15_of_31 h)

theorem mixedHubTheorem_of_ddMin31_39 (h : DucoffeDumitruMin 31 39) : MixedHubTheorem.{u} :=
  mixedHubTheorem_of_ddMin39 (DucoffeDumitru.ducoffeDumitruMin_15_of_31 h)

theorem twoDegreeFourTheorem_of_ddMin31_40 (h : DucoffeDumitruMin 31 40) :
    TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of_ddMin40 (DucoffeDumitru.ducoffeDumitruMin_15_of_31 h)

theorem allThreeTheorems_of_ddMin31_40 (h : DucoffeDumitruMin 31 40) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_ddMin40 (DucoffeDumitru.ducoffeDumitruMin_15_of_31 h)

open DucoffeDumitru in
theorem allThreeTheorems_of_bounded31
    (h : ∀ n, 31 < n → n ≤ 40 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree < degreeCutoff n → ¬IsReducedMinCounterexample G) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_ddMin31_40 (ducoffeDumitruMin_31_of_bounded le_rfl h)

open DucoffeDumitru in
theorem allThreeTheorems_of_sms31
    (h : ∀ n, 31 < n → n ≤ 40 →
      SMSRefuted n (fun G _ => SatE1 G) ∨ SMSRefuted n (fun G _ => SatE2 G)) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_dd40 (theorem51_part1_of_sms31 h)

open DucoffeDumitru.TableOne in
theorem allThreeTheorems_of_tableOne31
    (h : ∀ n, 31 < n → n ≤ 40 → Refutation (e1 n) ∨ Refutation (e2 n)) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_ddMin31_40 (DucoffeDumitru.ducoffeDumitruMin_31_of_tableOne h)

open DucoffeDumitru.Gate DucoffeDumitru.TableOne in
/-- Only the low-degree half of either encoding is needed on each remaining order. -/
theorem allThreeTheorems_of_boundedTableOne31
    (h : ∀ n, 31 < n → n ≤ 40 →
      Refutation (both (e1 n) (below n)) ∨ Refutation (both (e2 n) (below n))) :
    SingleHubTheorem.{u} ∧ TwoDegreeFourTheorem.{u} ∧ MixedHubTheorem.{u} :=
  allThreeTheorems_of_tableOne31 fun n hn hl =>
    (h n hn hl).imp (split_e1 hl).2.mp (split_e2 (by omega) hl).2.mp

/-- The single-hub conclusion for every order when the hub degree is at least nine. -/
theorem singleHub_of_degree_ge_nine {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {h : V} (hdiam : DiamLE G 4) (hd : 9 ≤ G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) : HasDyadicCycle G := by
  by_cases hn : Fintype.card V ≤ 38
  · apply DucoffeDumitru.hasDyadicCycle_of_large_hub (h := h) hcub (by omega)
    unfold DucoffeDumitru.degreeCutoff
    split_ifs <;> omega
  exact hasDyadicCycle_of_four_or_eight
    (singleHub_four_or_eight_of_gt_38 hdiam (h := h) (by omega) hcub (by omega))

/-- A direct alternative to the general minimal-counterexample reduction. The original hub
survives, so its parity and degree can both be used in the remaining cases. -/
theorem singleHubTheorem_of_bounded31
    (small : ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : V),
      SingleHubCore.Core G h → 31 < Fintype.card V → Fintype.card V ≤ 38 →
      G.degree h < DucoffeDumitru.degreeCutoff (Fintype.card V) →
      Even (3 * (Fintype.card V - 1) + G.degree h) → HasDyadicCycle G) :
    SingleHubTheorem.{u} := by
  intro V _ G _ h hdiam hd hcub
  refine ⟨?_, fun h40 => singleHub_four_or_eight_of_gt_38 hdiam hd hcub (by omega)⟩
  by_contra hno
  have no4 : ¬HasCycleOfLength G 4 := fun h4 => hno h4.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h8 => hno (hasDyadicCycle_of_four_or_eight (Or.inr h8))
  have C : SingleHubCore.Core G h := ⟨hdiam,hd,hcub,no4,no8⟩
  have hn := (card_le_38_of_single_hub hdiam hd hcub no4 no8).2
  by_cases h31 : Fintype.card V ≤ 31
  · let _ : Nonempty V := ⟨h⟩
    apply hno
    refine DucoffeDumitru.hasDyadicCycle_of_le_31 ?_ h31
    intro v
    by_cases hv : v = h
    · rw [hv]; omega
    · rw [hcub v hv]
  by_cases hcut : G.degree h < DucoffeDumitru.degreeCutoff (Fintype.card V)
  · exact hno (small V G h C (by omega) hn hcut C.even_hub_degree)
  exact hno (DucoffeDumitru.hasDyadicCycle_of_large_hub hcub (by omega) (by omega))

end MathProofs.ErdosGyarfas.DiameterFour
