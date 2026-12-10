import MathProofs.Erdos902.PaleyRepair.Relaxation
import MathProofs.Erdos902.PaleyRepair.Certificates
import MathProofs.Erdos902.PaleyRepair.Transport
import Mathlib.Tactic.LinearCombination

/-!
# The headline theorem

**Theorem (`headline`).** For every vertex `v` of the Paley tournament `P₆₇`, no tournament
obtained from `P₆₇ − v` by reversing at most 20 arcs has Schütte's property `S_4`.

The proof assembles the earlier files:

1. `exists_big_gain` (covering relaxation, profile tables, knapsack): some centre `w` has at
   least 16 reversed arcs `x → w` with `x ∈ M w`.
2. `exists_auto` (multiplier symmetry): pulling the repair back along an automorphism of `T`
   moves `w` to `0 ∈ A` or `1 ∈ B` and keeps the number of reversed arcs and `S_4`.
3. Since `|M 0| = 16` and `|M 1| = 17`, the repair contains one of the 18 seeds, and the
   kernel-checked certificates (`Certificates`) refute every seed (`checkCert_sound`).
4. Translation by `v + 1` identifies `P₆₇ − v` with `T = P₆₇ − 66` (`shiftEquiv`).
-/

namespace PaleyRepair

/-! ## The seeds -/

/-- The seed at the centre `0`. -/
theorem seed_zero {U : V → V → Prop} (hU : IsTournament U) (hS : HasSchutte 4 U)
    (hR : (reversedArcs T U).card ≤ 20) (hG : 16 ≤ (Gset U 0).card) : False := by
  have hM : (M 0).card = 16 := by rw [card_M]; exact Mlist_zero_length
  have heq : Gset U 0 = M 0 := Finset.eq_of_subset_of_card_le (Gset_subset_M U 0) (by omega)
  have hinv : Inv U (seedState (0 : V).val (Mlist (0 : V).val)) := by
    refine inv_seedState (Mlist_nodup _) (fun x hx => lt_of_mem_Mlist hx) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_Mlist.1 hx
    have hy' : y ∈ Gset U 0 := heq ▸ hy
    exact ⟨(mem_M.1 hy).2, (mem_Gset.1 hy').2⟩
  exact checkCert_sound hU hS hR hinv certA certA_checks

/-- The seeds at the centre `1`. -/
theorem seed_one {U : V → V → Prop} (hU : IsTournament U) (hS : HasSchutte 4 U)
    (hR : (reversedArcs T U).card ≤ 20) (hG : 16 ≤ (Gset U 1).card) : False := by
  have hM : (M 1).card = 17 := by rw [card_M]; exact Mlist_one_length
  -- all of `M 1` but at most one vertex `y` is reversed into `1`
  obtain ⟨y, hyM, hy⟩ : ∃ y ∈ M 1, ∀ x ∈ M 1, x ≠ y → x ∈ Gset U 1 := by
    by_cases hall : M 1 ⊆ Gset U 1
    · obtain ⟨y, hy⟩ : (M 1).Nonempty := Finset.card_pos.1 (by omega)
      exact ⟨y, hy, fun x hx _ => hall hx⟩
    · obtain ⟨y, hyM, hyG⟩ := Finset.not_subset.1 hall
      refine ⟨y, hyM, fun x hx hxy => ?_⟩
      have hsub : Gset U 1 ⊆ (M 1).erase y := fun z hz =>
        Finset.mem_erase.2 ⟨fun h => hyG (h ▸ hz), Gset_subset_M U 1 hz⟩
      have hcard : ((M 1).erase y).card = 16 := by rw [Finset.card_erase_of_mem hyM, hM]
      have heq : Gset U 1 = (M 1).erase y := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [heq]
      exact Finset.mem_erase.2 ⟨hxy, hx⟩
  -- the certificate for skipping `y`
  have hyl : y.val ∈ Mlist 1 := mem_Mlist (c := 1) |>.2 ⟨y, hyM, rfl⟩
  obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.1 hyl
  have hlen : (Mlist 1).length = 17 := Mlist_one_length
  have hok := seedOkB_all i (by omega)
  have hgetD : (Mlist 1).getD i 0 = y.val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hiy]
  rw [seedOkB, hgetD] at hok
  have hinv : Inv U (seedState (1 : V).val ((Mlist (1 : V).val).erase y.val)) := by
    refine inv_seedState ((Mlist_nodup _).erase _)
      (fun x hx => lt_of_mem_Mlist (List.mem_of_mem_erase hx)) fun x hx => ?_
    rw [(Mlist_nodup _).mem_erase_iff] at hx
    obtain ⟨hxy, hxM⟩ := hx
    obtain ⟨z, hz, rfl⟩ := mem_Mlist.1 hxM
    have hzy : z ≠ y := fun h => hxy (by rw [h])
    exact ⟨(mem_M.1 hz).2, (mem_Gset.1 (hy z hz hzy)).2⟩
  exact checkCert_sound hU hS hR hinv _ hok

/-! ## The repair on `V` -/

/-- Pulling a repair back along an automorphism moves the centre. -/
theorem card_Gset_pull (a : Auto) (U : V → V → Prop) (c : V) :
    (Gset (pull a.σ U) c).card = (Gset U (a.σ c)).card := by
  have h : (Gset (pull a.σ U) c).map a.σ.toEmbedding = Gset U (a.σ c) := by
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_Gset, pull]
    constructor
    · rintro ⟨x, ⟨hxM, hxU⟩, rfl⟩
      refine ⟨?_, hxU⟩
      rw [M_map]
      exact Finset.mem_map_of_mem _ hxM
    · rintro ⟨hyM, hyU⟩
      rw [M_map] at hyM
      obtain ⟨x, hxM, rfl⟩ := Finset.mem_map.1 hyM
      exact ⟨x, ⟨hxM, hyU⟩, rfl⟩
  rw [← h, Finset.card_map]

/-- **No repair of `T = P₆₇ − 66`.** A tournament on `V` obtained from `T` by reversing at most
20 arcs does not have property `S_4`. -/
theorem no_repair_fin66 (U : V → V → Prop) (hU : IsTournament U)
    (hR : (reversedArcs T U).card ≤ 20) : ¬ HasSchutte 4 U := by
  intro hS
  obtain ⟨w, hw⟩ := exists_big_gain U hU hS hR
  obtain ⟨a, ha⟩ := exists_auto w
  have hU' : IsTournament (pull a.σ U) := isTournament_pull a.σ hU
  have hS' : HasSchutte 4 (pull a.σ U) := (hasSchutte_pull_iff a.σ U 4).2 hS
  have hR' : (reversedArcs T (pull a.σ U)).card ≤ 20 := by
    rw [card_reversedArcs_pull_auto a.σ T U a.hT]
    exact hR
  have hG : 16 ≤ (Gset (pull a.σ U) (base w)).card := by
    rw [card_Gset_pull a U (base w), ha]
    exact hw
  rcases (show base w = 0 ∨ base w = 1 by unfold base; split_ifs <;> simp) with hb | hb
  · rw [hb] at hG
    exact seed_zero hU' hS' hR' hG
  · rw [hb] at hG
    exact seed_one hU' hS' hR' hG

/-! ## Every deleted vertex -/

/-- Translation by `v + 1` maps `V` onto the vertices of `P₆₇` other than `v`. -/
def shiftEquiv (v : ZMod 67) : V ≃ {z : ZMod 67 // z ≠ v} where
  toFun i := ⟨emb i + v + 1, fun h => emb_ne_66 i (by
    rw [← neg_one_eq_66]
    linear_combination h)⟩
  invFun z := ofZ (z.1 - v - 1) (fun h => z.2 (by
    rw [← neg_one_eq_66] at h
    linear_combination h))
  left_inv i := emb_injective (by simp only [emb_ofZ]; ring)
  right_inv z := Subtype.ext (by simp only [emb_ofZ]; ring)

theorem paley_add (x y c : ZMod 67) : paley (x + c) (y + c) ↔ paley x y := by
  unfold paley
  simp only [ne_eq, add_left_inj, add_sub_add_right_eq_sub]

theorem pull_shift_paleyDel (v : ZMod 67) : pull (shiftEquiv v) (paleyDel v) = T := by
  funext i j
  apply propext
  show paley (emb i + v + 1) (emb j + v + 1) ↔ T i j
  have h := paley_add (emb i) (emb j) (v + 1)
  rw [← add_assoc, ← add_assoc] at h
  rw [h, T_iff_paley]

/-- **Headline.** For every vertex `v` of `P₆₇`, no tournament obtained from `P₆₇ − v` by
reversing at most 20 arcs has property `S_4`. -/
theorem headline : Headline := by
  intro v S hS hR hS4
  refine no_repair_fin66 (pull (shiftEquiv v) S) (isTournament_pull _ hS) ?_
    ((hasSchutte_pull_iff (shiftEquiv v) S 4).2 hS4)
  rw [← pull_shift_paleyDel v, card_reversedArcs_pull]
  exact hR

end PaleyRepair

#print axioms PaleyRepair.headline
#print axioms PaleyRepair.no_repair_fin66
#print axioms PaleyRepair.holes_card
