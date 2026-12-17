/-
  `LD8/CaseU_Le2_Tools.lean`: Barrier 1 (`P8-A`) Tools (`PROOF_1C_D8.md` §2.2–§2.3):
  - `c6free_bipartite_NR_bound` (Lemma C3(2), corrected `PDREV` Tool (2))
  - `c6free_R_card_one_p3free` (Lemma C4, Unified Tool (3), addition form per `MINOR-3`)
  - `card_edgeFinset_decomp_at_vertex`
-/

import LD8.CommonP3u
import LD3.CommonC6

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3

/-- **Lemma C3(2) (`PROOF_1C_D8.md` §2.2):** Subtraction-free bipartite `F[N(v), R]` bound
    incorporating `PDREV.md`'s fix (`c(k) = 2` if `k ≥ 2` else `1`). -/
theorem c6free_bipartite_NR_bound {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hC6 : IsC6Free F) (v : W) :
    let N := F.neighborFinset v
    let R := (Finset.univ.erase v) \ N
    let eNR := ∑ u ∈ R, (F.neighborFinset u ∩ N).card
    eNR ≤ 2 * R.card ∨ eNR + 4 ≤ N.card + 2 * R.card ∨ eNR + 1 ≤ N.card + R.card := by
  intro N R eNR
  let A : W → Finset W := fun u => F.neighborFinset u ∩ N
  let R3 := R.filter fun u => 3 ≤ (A u).card
  let R2 := R.filter fun u => (A u).card = 2
  let R1 := R.filter fun u => (A u).card ≤ 1
  have hdisj_NR : Disjoint N R := by
    rw [Finset.disjoint_left]
    intro w hwN hwR
    exact (Finset.mem_sdiff.mp hwR).2 hwN
  have hvN : v ∉ N := fun hv => F.loopless.irrefl v ((F.mem_neighborFinset v v).mp hv)
  have hvR : v ∉ R := fun hv => Finset.notMem_erase v Finset.univ (Finset.mem_sdiff.mp hv).1
  have hA_disj : ∀ r₁ ∈ R3, ∀ r₂ ∈ R3 ∪ R2, r₁ ≠ r₂ → Disjoint (A r₁) (A r₂) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.disjoint_left]
    intro w₂ hw₂1 hw₂2
    have h1_ge3 : 3 ≤ (A r₁).card := (Finset.mem_filter.mp hr₁).2
    have h2_ge2 : 2 ≤ (A r₂).card := by
      rcases Finset.mem_union.mp hr₂ with hr2_3 | hr2_2
      · have := (Finset.mem_filter.mp hr2_3).2; omega
      · have := (Finset.mem_filter.mp hr2_2).2; omega
    have hr1R : r₁ ∈ R := (Finset.mem_filter.mp hr₁).1
    have hr2R : r₂ ∈ R := by
      rcases Finset.mem_union.mp hr₂ with h | h <;> exact (Finset.mem_filter.mp h).1
    have hw₃_pos : 0 < ((A r₂).erase w₂).card := by
      rw [Finset.card_erase_of_mem hw₂2]; omega
    obtain ⟨w₃, hw₃⟩ := Finset.card_pos.mp hw₃_pos
    have hw32 : w₃ ≠ w₂ := (Finset.mem_erase.mp hw₃).1
    have hw₃A : w₃ ∈ A r₂ := (Finset.mem_erase.mp hw₃).2
    have hw₁_pos : 0 < (((A r₁).erase w₂).erase w₃).card := by
      have h1 : 2 ≤ ((A r₁).erase w₂).card := by
        rw [Finset.card_erase_of_mem hw₂1]; omega
      by_cases hmem : w₃ ∈ (A r₁).erase w₂
      · rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hw₁_pos
    have hw13 : w₁ ≠ w₃ := (Finset.mem_erase.mp hw₁).1
    have hw12 : w₁ ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).1
    have hw₁A : w₁ ∈ A r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).2
    have hw₁N : w₁ ∈ N := (Finset.mem_inter.mp hw₁A).2
    have hw₂N : w₂ ∈ N := (Finset.mem_inter.mp hw₂1).2
    have hw₃N : w₃ ∈ N := (Finset.mem_inter.mp hw₃A).2
    have hNR_ne : ∀ w ∈ N, ∀ r ∈ R, w ≠ r := fun w hw r hr heq =>
      Finset.disjoint_left.mp hdisj_NR hw (heq ▸ hr)
    have hvN_ne : ∀ w ∈ N, v ≠ w := fun w hw heq => hvN (heq ▸ hw)
    have hvR_ne : ∀ r ∈ R, v ≠ r := fun r hr heq => hvR (heq ▸ hr)
    exact false_of_six_cycle_ld8 hC6 v w₁ r₁ w₂ r₂ w₃
      (hvN_ne w₁ hw₁N) (hvR_ne r₁ hr1R) (hvN_ne w₂ hw₂N) (hvR_ne r₂ hr2R) (hvN_ne w₃ hw₃N)
      (hNR_ne w₁ hw₁N r₁ hr1R) hw12 (hNR_ne w₁ hw₁N r₂ hr2R) hw13
      (hNR_ne w₂ hw₂N r₁ hr1R).symm hne (hNR_ne w₃ hw₃N r₁ hr1R).symm
      (hNR_ne w₂ hw₂N r₂ hr2R) hw32.symm
      (hNR_ne w₃ hw₃N r₂ hr2R).symm
      ((F.mem_neighborFinset v w₁).mp hw₁N)
      ((F.mem_neighborFinset r₁ w₁).mp (Finset.mem_inter.mp hw₁A).1).symm
      ((F.mem_neighborFinset r₁ w₂).mp (Finset.mem_inter.mp hw₂1).1)
      ((F.mem_neighborFinset r₂ w₂).mp (Finset.mem_inter.mp hw₂2).1).symm
      ((F.mem_neighborFinset r₂ w₃).mp (Finset.mem_inter.mp hw₃A).1)
      ((F.mem_neighborFinset v w₃).mp hw₃N).symm
  let U₃ := R3.biUnion A
  have hU3_sub : U₃ ⊆ N := by
    intro w hw
    obtain ⟨_, _, hwA⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_inter.mp hwA).2
  have hU3_card : U₃.card = ∑ u ∈ R3, (A u).card := by
    refine Finset.card_biUnion fun r₁ hr₁ r₂ hr₂ hne =>
      hA_disj r₁ hr₁ r₂ (Finset.mem_union_left R2 hr₂) hne
  have hU3_le_N : U₃.card ≤ N.card := Finset.card_le_card hU3_sub
  have hR_part : R = R3 ∪ (R2 ∪ R1) := by
    ext u
    simp only [Finset.mem_union, R3, R2, R1, Finset.mem_filter]
    constructor
    · intro hu; rcases (by omega : 3 ≤ (A u).card ∨ (A u).card = 2 ∨ (A u).card ≤ 1) with
        h | h | h <;> [exact Or.inl ⟨hu, h⟩; exact Or.inr (Or.inl ⟨hu, h⟩); exact Or.inr (Or.inr ⟨hu, h⟩)]
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hd321 : Disjoint R3 (R2 ∪ R1) := by
    rw [Finset.disjoint_left]
    intro u hu hrest
    have h3 := (Finset.mem_filter.mp hu).2
    rcases Finset.mem_union.mp hrest with h2 | h1
    · have := (Finset.mem_filter.mp h2).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  have hd21 : Disjoint R2 R1 := by
    rw [Finset.disjoint_left]
    intro u hu2 hu1
    have h2 := (Finset.mem_filter.mp hu2).2
    have h1 := (Finset.mem_filter.mp hu1).2
    omega
  have hR_card : R.card = R3.card + R2.card + R1.card := by
    have h := congrArg Finset.card hR_part
    rw [Finset.card_union_of_disjoint hd321, Finset.card_union_of_disjoint hd21] at h
    omega
  have heNR_eq : eNR = U₃.card + ∑ u ∈ R2, (A u).card + ∑ u ∈ R1, (A u).card := by
    change ∑ u ∈ R, (A u).card = _
    conv_lhs => rw [hR_part, Finset.sum_union hd321, Finset.sum_union hd21]
    rw [hU3_card]
    omega
  have hR2_sum : ∑ u ∈ R2, (A u).card = 2 * R2.card := by
    calc
      ∑ u ∈ R2, (A u).card = ∑ _u ∈ R2, 2 := Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
      _ = R2.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 2 * R2.card := Nat.mul_comm _ _
  have hR1_sum : ∑ u ∈ R1, (A u).card ≤ R1.card := by
    calc
      ∑ u ∈ R1, (A u).card ≤ ∑ _u ∈ R1, 1 := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
      _ = R1.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one]
  by_cases hq0 : R3.card = 0
  · have hU0 : U₃.card = 0 := by
      have h0 : R3 = ∅ := Finset.card_eq_zero.mp hq0
      simp [U₃, h0]
    left; omega
  · by_cases hds : U₃.card + 2 ≤ N.card
    · right; left; omega
    · have hR2_empty : R2.card = 0 := by
        by_contra hR2_pos
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < R2.card)
        have hAu_sub : A u ⊆ N \ U₃ := by
          intro w hw
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun hwU => ?_⟩
          obtain ⟨r₁, hr₁, hwr1⟩ := Finset.mem_biUnion.mp hwU
          have hne : r₁ ≠ u := fun heq => by
            have h3 := (Finset.mem_filter.mp hr₁).2
            have h2 := (Finset.mem_filter.mp hu).2
            subst heq; omega
          exact Finset.disjoint_left.mp (hA_disj r₁ hr₁ u (Finset.mem_union_right R3 hu) hne) hwr1 hw
        have hAu2 : (A u).card = 2 := (Finset.mem_filter.mp hu).2
        have hsdiff := Finset.card_sdiff_add_card_eq_card hU3_sub
        have hle := Finset.card_le_card hAu_sub
        omega
      rw [hR2_empty, mul_zero] at hR2_sum
      right; right; omega

/-- **Lemma C4 (`PROOF_1C_D8.md` §2.3):** Unified Tool (3) (`|R| = 1`, `P₃`-avoidance in `F[N]`),
    stated cleanly in addition form (`CRITIQUE_1C.md` `MINOR-3`). -/
theorem c6free_R_card_one_p3free {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hC6 : IsC6Free F) (v r : W) (hr : r ∉ insert v (F.neighborFinset v))
    (h5 : 5 ≤ (F.neighborFinset v).card)
    (hA : (F.neighborFinset v).card ≤ (F.neighborFinset r ∩ F.neighborFinset v).card + 1) :
    2 * (F.induce (F.neighborFinset v : Set W)).edgeFinset.card ≤ (F.neighborFinset v).card := by
  set N := F.neighborFinset v
  set A := F.neighborFinset r ∩ N
  have hr_ne_v : r ≠ v := fun h => hr (by rw [h]; exact Finset.mem_insert_self v (F.neighborFinset v))
  have hr_not_N : r ∉ N := fun h => hr (Finset.mem_insert_of_mem h)
  have hv_not_N : v ∉ N := fun h => F.loopless.irrefl v ((F.mem_neighborFinset v v).mp h)
  have hdeg_le1 : ∀ w : (N : Set W), (F.induce (N : Set W)).degree w ≤ 1 := by
    intro w
    by_contra hge2
    have h2 : 1 < ((F.induce (N : Set W)).neighborFinset w).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨w₂, hw₂, w₄, hw₄, hw24⟩ := Finset.one_lt_card.mp h2
    have hw2_adj : F.Adj w.1 w₂.1 := by
      simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] using hw₂
    have hw4_adj : F.Adj w.1 w₄.1 := by
      simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] using hw₄
    have hw2_ne_w : w₂.1 ≠ w.1 := (F.ne_of_adj hw2_adj).symm
    have hw4_ne_w : w₄.1 ≠ w.1 := (F.ne_of_adj hw4_adj).symm
    have hw24_val : w₂.1 ≠ w₄.1 := fun h => hw24 (Subtype.ext h)
    have hA_sub : A ⊆ N := Finset.inter_subset_right
    have hNA_le1 : (N \ A).card ≤ 1 := by
      have hsum := Finset.card_sdiff_add_card_eq_card hA_sub
      omega
    have hor : w₂.1 ∈ A ∨ w₄.1 ∈ A := by
      by_contra hnot
      push Not at hnot
      have hsub : ({w₂.1, w₄.1} : Finset W) ⊆ N \ A := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨w₂.2, hnot.1⟩
        · exact Finset.mem_sdiff.mpr ⟨w₄.2, hnot.2⟩
      have hcard2 : ({w₂.1, w₄.1} : Finset W).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hw24_val]), Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      omega
    have hclose : ∀ {a b : (N : Set W)}, a ≠ b → a ≠ w → b ≠ w →
        F.Adj w.1 a.1 → F.Adj w.1 b.1 → a.1 ∈ A → False := by
      intro a b hab haw hbw hwa hwb haA
      have ha1 : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have haw1 : a.1 ≠ w.1 := fun h => haw (Subtype.ext h)
      have hbw1 : b.1 ≠ w.1 := fun h => hbw (Subtype.ext h)
      let A' := ((A.erase a.1).erase w.1).erase b.1
      have hA_ge4 : 4 ≤ A.card := by
        have hA' : N.card ≤ A.card + 1 := hA
        omega
      have hA'_pos : 0 < A'.card := by
        have h1 : 3 ≤ (A.erase a.1).card := by
          rw [Finset.card_erase_of_mem haA]; omega
        have h2 : 2 ≤ ((A.erase a.1).erase w.1).card := by
          by_cases hw_mem : w.1 ∈ A.erase a.1
          · rw [Finset.card_erase_of_mem hw_mem]; omega
          · rw [Finset.erase_eq_of_notMem hw_mem]; omega
        by_cases hb_mem : b.1 ∈ (A.erase a.1).erase w.1
        · dsimp [A']; rw [Finset.card_erase_of_mem hb_mem]; omega
        · dsimp [A']; rw [Finset.erase_eq_of_notMem hb_mem]; omega
      obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hA'_pos
      have hw1b : w₁ ≠ b.1 := (Finset.mem_erase.mp hw₁).1
      have hw1w : w₁ ≠ w.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).1
      have hw1a : w₁ ≠ a.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).2).1
      have hw1A : w₁ ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw₁).2).2).2
      have hw1N : w₁ ∈ N := hA_sub hw1A
      have haN : a.1 ∈ N := a.2
      have hwN : w.1 ∈ N := w.2
      have hbN : b.1 ∈ N := b.2
      exact false_of_six_cycle_ld8 hC6 v w₁ r a.1 w.1 b.1
        (fun h => hv_not_N (by rw [h]; exact hw1N)) hr_ne_v.symm
        (fun h => hv_not_N (by rw [h]; exact haN))
        (fun h => hv_not_N (by rw [h]; exact hwN))
        (fun h => hv_not_N (by rw [h]; exact hbN))
        (fun h => hr_not_N (by rw [← h]; exact hw1N)) hw1a hw1w hw1b
        (fun h => hr_not_N (by rw [h]; exact haN))
        (fun h => hr_not_N (by rw [h]; exact hwN))
        (fun h => hr_not_N (by rw [h]; exact hbN))
        haw1 ha1 hbw1.symm
        ((F.mem_neighborFinset v w₁).mp hw1N)
        ((F.mem_neighborFinset r w₁).mp (Finset.mem_inter.mp hw1A).1).symm
        ((F.mem_neighborFinset r a.1).mp (Finset.mem_inter.mp haA).1)
        hwa.symm hwb ((F.mem_neighborFinset v b.1).mp b.2).symm
    rcases hor with hw2A | hw4A
    · exact hclose hw24 (fun h => hw2_ne_w (congrArg Subtype.val h))
        (fun h => hw4_ne_w (congrArg Subtype.val h)) hw2_adj hw4_adj hw2A
    · exact hclose hw24.symm (fun h => hw4_ne_w (congrArg Subtype.val h))
        (fun h => hw2_ne_w (congrArg Subtype.val h)) hw4_adj hw2_adj hw4A
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (F.induce (N : Set W))
  have hsum : ∑ w : (N : Set W), (F.induce (N : Set W)).degree w ≤ N.card := by
    calc
      ∑ w : (N : Set W), (F.induce (N : Set W)).degree w ≤ ∑ _w : (N : Set W), 1 :=
        Finset.sum_le_sum fun w _ => hdeg_le1 w
      _ = Fintype.card (N : Set W) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, mul_one]
      _ = N.card := Fintype.card_coe N
  omega

/-- Exact edge decomposition of `F` around a vertex `v` into `v`-incident, `N(v)`-internal,
    `N(v)`–`R` crossing, and `R`-internal edges. -/
lemma card_edgeFinset_decomp_at_vertex {W : Type*} [Fintype W] (F : SimpleGraph W) (v : W) :
    let N := F.neighborFinset v
    let R := (Finset.univ.erase v) \ N
    F.edgeFinset.card =
      F.degree v + (F.induce (N : Set W)).edgeFinset.card +
      (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + (F.induce (R : Set W)).edgeFinset.card := by
  intro N R
  let Ev := F.edgeFinset.filter fun e => v ∈ e
  let ENN := F.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ N
  let ENR := F.edgeFinset.filter fun e => (∃ x ∈ e, x ∈ N) ∧ (∃ y ∈ e, y ∈ R)
  let ERR := F.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ R
  have hdisj_NR : Disjoint N R := disjoint_sdiff_self_right
  have hvN : v ∉ N := fun h => F.loopless.irrefl v ((F.mem_neighborFinset v v).mp h)
  have hvR : v ∉ R := fun h => Finset.notMem_erase v Finset.univ (Finset.mem_sdiff.mp h).1
  have hpart : ∀ x : W, x = v ∨ x ∈ N ∨ x ∈ R := fun x => by
    by_cases hxv : x = v
    · exact Or.inl hxv
    · by_cases hxN : x ∈ N
      · exact Or.inr (Or.inl hxN)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩, hxN⟩))
  have hcov : F.edgeFinset = Ev ∪ (ENN ∪ (ENR ∪ ERR)) := by
    ext e
    simp only [Finset.mem_union, Ev, ENN, ENR, ERR, Finset.mem_filter]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : F.Adj x y := F.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
        by_cases hxv : x = v
        · subst hxv; exact Or.inl ⟨he, Sym2.mem_mk_left x y⟩
        · by_cases hyv : y = v
          · subst hyv; exact Or.inl ⟨he, Sym2.mem_mk_right x y⟩
          · rcases hpart x with rfl | hxN | hxR
            · exact absurd rfl hxv
            · rcases hpart y with rfl | hyN | hyR
              · exact absurd rfl hyv
              · refine Or.inr (Or.inl ⟨he, fun z hz => ?_⟩)
                rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
              · exact Or.inr (Or.inr (Or.inl ⟨he, ⟨x, Sym2.mem_mk_left x y, hxN⟩,
                  ⟨y, Sym2.mem_mk_right x y, hyR⟩⟩))
            · rcases hpart y with rfl | hyN | hyR
              · exact absurd rfl hyv
              · exact Or.inr (Or.inr (Or.inl ⟨he, ⟨y, Sym2.mem_mk_right x y, hyN⟩,
                  ⟨x, Sym2.mem_mk_left x y, hxR⟩⟩))
              · refine Or.inr (Or.inr (Or.inr ⟨he, fun z hz => ?_⟩))
                rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
    · rintro (h | h | h | h) <;> exact h.1
  have hdisj_v : Disjoint Ev (ENN ∪ (ENR ∪ ERR)) := by
    rw [Finset.disjoint_left]
    intro e hev hrest
    have hv_mem := (Finset.mem_filter.mp hev).2
    simp only [Finset.mem_union, ENN, ENR, ERR, Finset.mem_filter] at hrest
    rcases hrest with ⟨_, hN⟩ | ⟨heF, ⟨x, hx, hxN⟩, ⟨y, hy, hyR⟩⟩ | ⟨_, hR⟩
    · exact hvN (hN v hv_mem)
    · induction e using Sym2.ind with
      | _ a b =>
        have hadj := F.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heF)
        rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
        · rcases Sym2.mem_iff.mp hy with hya | hyb
          · exact hvR (hya ▸ hyR)
          · exact (Finset.mem_sdiff.mp (hyb ▸ hyR)).2 ((F.mem_neighborFinset v b).mpr hadj)
        · rcases Sym2.mem_iff.mp hy with hya | hyb
          · exact (Finset.mem_sdiff.mp (hya ▸ hyR)).2 ((F.mem_neighborFinset v a).mpr hadj.symm)
          · exact hvR (hyb ▸ hyR)
    · exact hvR (hR v hv_mem)
  have hdisj_NN : Disjoint ENN (ENR ∪ ERR) := by
    rw [Finset.disjoint_left]
    intro e hNN hrest
    have hN := (Finset.mem_filter.mp hNN).2
    simp only [Finset.mem_union, ENR, ERR, Finset.mem_filter] at hrest
    rcases hrest with ⟨_, _, y, hy, hyR⟩ | ⟨_, hR⟩
    · exact Finset.disjoint_left.mp hdisj_NR (hN y hy) hyR
    · induction e using Sym2.ind with
      | _ a b =>
        exact Finset.disjoint_left.mp hdisj_NR
          (hN a (Sym2.mem_mk_left a b)) (hR a (Sym2.mem_mk_left a b))
  have hdisj_NR_RR : Disjoint ENR ERR := by
    rw [Finset.disjoint_left]
    intro e hNR hRR
    obtain ⟨_, ⟨x, hx, hxN⟩, _⟩ := Finset.mem_filter.mp hNR
    exact Finset.disjoint_left.mp hdisj_NR hxN ((Finset.mem_filter.mp hRR).2 x hx)
  have hsplit : F.edgeFinset.card = Ev.card + ENN.card + ENR.card + ERR.card := by
    rw [hcov, Finset.card_union_of_disjoint hdisj_v, Finset.card_union_of_disjoint hdisj_NN,
      Finset.card_union_of_disjoint hdisj_NR_RR]
    omega
  have hEv_eq : Ev.card = F.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun y _ => s(v, y)) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((F.mem_neighborFinset v y).mp hy),
        Sym2.mem_mk_left v y⟩
    · intro y₁ _ y₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd (by simp [h]) (fun h0 : v = y₂ => hvN (h0 ▸ ‹_›))
    · intro e he
      obtain ⟨heF, hv_mem⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj := F.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heF)
        rcases Sym2.mem_iff.mp hv_mem with hvx | hvy
        · exact ⟨y, (F.mem_neighborFinset v y).mpr (hvx ▸ hadj), hvx ▸ rfl⟩
        · exact ⟨x, (F.mem_neighborFinset v x).mpr (hvy ▸ hadj.symm), hvy ▸ Sym2.eq_swap⟩
  have hind_eq : ∀ (S : Finset W),
      (F.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ S).card =
        (F.induce (S : Set W)).edgeFinset.card := by
    intro S
    symm
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : F.Adj x.1 y.1 := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using he
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, fun z hz => ?_⟩
        rw [Sym2.map_mk, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> [exact x.2; exact y.2]
    · intro _ _ _ _ heq; exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      obtain ⟨heF, heS⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj := F.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heF)
        refine ⟨s(⟨x, heS x (Sym2.mem_mk_left x y)⟩, ⟨y, heS y (Sym2.mem_mk_right x y)⟩),
          ?_, by simp⟩
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using hadj
  have hENR_eq : ENR.card = ∑ u ∈ R, (F.neighborFinset u ∩ N).card := by
    symm
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpR, hp2⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hadj, hpN⟩ := Finset.mem_inter.mp hp2
      exact Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr ((F.mem_neighborFinset p.1 p.2).mp hadj),
          ⟨p.2, Sym2.mem_mk_right _ _, hpN⟩, ⟨p.1, Sym2.mem_mk_left _ _, hpR⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁R := (Finset.mem_sigma.mp hp₁).1
      have hp₂N := (Finset.mem_inter.mp (Finset.mem_sigma.mp hp₂).2).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Sigma.ext h1 (heq_of_eq h2)
      · exact absurd (h1 ▸ hp₁R) (fun h => Finset.disjoint_left.mp hdisj_NR hp₂N h)
    · intro e he
      obtain ⟨heF, ⟨x, hx, hxN⟩, ⟨y, hy, hyR⟩⟩ := Finset.mem_filter.mp he
      have hxy_ne : x ≠ y := fun h => Finset.disjoint_left.mp hdisj_NR hxN (h ▸ hyR)
      induction e using Sym2.ind with
      | _ a b =>
        have hadj := F.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heF)
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact absurd rfl hxy_ne
        · exact ⟨⟨y, x⟩, Finset.mem_sigma.mpr ⟨hyR, Finset.mem_inter.mpr
            ⟨(F.mem_neighborFinset y x).mpr hadj.symm, hxN⟩⟩, Sym2.eq_swap⟩
        · exact ⟨⟨y, x⟩, Finset.mem_sigma.mpr ⟨hyR, Finset.mem_inter.mpr
            ⟨(F.mem_neighborFinset y x).mpr hadj, hxN⟩⟩, rfl⟩
        · exact absurd rfl hxy_ne
  rw [hsplit, hEv_eq, hind_eq N, hind_eq R, hENR_eq]

end LD8
