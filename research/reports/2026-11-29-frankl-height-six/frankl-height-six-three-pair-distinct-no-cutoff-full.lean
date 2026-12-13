import Mathlib

open Finset
namespace FranklThreePlaneCore

variable {α : Type*} [DecidableEq α]

def InterClosed (F : Finset (Finset α)) : Prop :=
  ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ∩ B ∈ F

theorem least_of_closed (F : Finset (Finset α)) (hc : InterClosed F)
    (s : Finset α) (hex : ∃ A ∈ F, s ⊆ A) :
    ∃ C ∈ F, s ⊆ C ∧ ∀ A ∈ F, s ⊆ A → C ⊆ A := by
  let F' := F.filter (s ⊆ ·)
  have ne : F'.Nonempty := by
    obtain ⟨A, hA, hsub⟩ := hex
    exact ⟨A, Finset.mem_filter.mpr ⟨hA, hsub⟩⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image F' Finset.card ne
  obtain ⟨hCF, hsC⟩ := Finset.mem_filter.mp hC
  refine ⟨C, hCF, hsC, ?_⟩
  intro A hA hsA
  have hCA : C ∩ A ∈ F' := Finset.mem_filter.mpr
      ⟨hc hCF hA, fun _ hx => Finset.mem_inter.mpr ⟨hsC hx, hsA hx⟩⟩
  have hEq : C ∩ A = C := Finset.eq_of_subset_of_card_le
    Finset.inter_subset_left (hmin _ hCA)
  exact hEq ▸ Finset.inter_subset_right

theorem rank_gap_forces_equal (F : Finset (Finset α)) (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    {A X B : Finset α} (hA : A ∈ F) (hX : X ∈ F) (hB : B ∈ F)
    (hAX : A ⊆ X) (hXB : X ⊆ B) (hr : r B ≤ r A + 1) :
    X = A ∨ X = B := by
  by_contra hn
  push Not at hn
  have t₁ := mono hA hX (Finset.ssubset_iff_subset_ne.mpr ⟨hAX, Ne.symm hn.1⟩)
  have t₂ := mono hX hB (Finset.ssubset_iff_subset_ne.mpr ⟨hXB, hn.2⟩)
  omega

theorem adjoining_private_point (F : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    {L P A : Finset α} {x : α}
    (hL : L ∈ F) (hP : P ∈ F) (hA : A ∈ F)
    (hlp : L ⊆ P) (hla : L ⊆ A)
    (hxp : x ∈ P) (hxa : x ∈ A) (hxl : x ∉ L)
    (hr : r P ≤ r L + 1) : P ⊆ A := by
  have hi := hc hP hA
  have hl : L ⊆ P ∩ A := fun _ h => Finset.mem_inter.mpr ⟨hlp h, hla h⟩
  rcases rank_gap_forces_equal F r mono hL hi hP hl Finset.inter_subset_left hr with he | he
  · exact False.elim (hxl (he ▸ Finset.mem_inter.mpr ⟨hxp,hxa⟩))
  · exact he ▸ Finset.inter_subset_right

theorem disjoint_excess_of_rank_four (F : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    {C A B : Finset α} (hC : C ∈ F) (hA : A ∈ F) (hB : B ∈ F)
    (hCA : C ⊆ A) (hCB : C ⊆ B) (hr : 4 ≤ r C) (hne : A ≠ B) :
    Disjoint (A \ C) (B \ C) := by
  have hi := hc hA hB
  have hsub : C ⊆ A ∩ B := fun _ h => Finset.mem_inter.mpr ⟨hCA h,hCB h⟩
  have hEq : A ∩ B = C := by
    rcases rank_gap_forces_equal F r mono hC hi hA hsub Finset.inter_subset_left
        (by have := top A hA; omega) with h | h
    · exact h
    · rcases rank_gap_forces_equal F r mono hC hi hB hsub Finset.inter_subset_right
          (by have := top B hB; omega) with h' | h'
      · exact h'
      · exact False.elim (hne (h.symm.trans h'))
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [Finset.mem_sdiff] at hx hy
  exact hx.2 (hEq ▸ Finset.mem_inter.mpr ⟨hx.1,hy.1⟩)


theorem pure_trace_pairwise (F : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    {L P Q A : Finset α}
    (hL : L ∈ F) (hP : P ∈ F) (hQ : Q ∈ F) (hA : A ∈ F)
    (hLP : L ⊆ P) (hLQ : L ⊆ Q) (hPA : P ⊆ A) (hnQ : ¬ Q ⊆ A)
    (hr : r Q ≤ r L + 1) : A ∩ Q = L ∧ P ∩ Q = L := by
  have hLA : L ⊆ A := hLP.trans hPA
  have hAQ := hc hA hQ
  have hh : L ⊆ A ∩ Q := fun _ hx => Finset.mem_inter.mpr ⟨hLA hx, hLQ hx⟩
  have he : A ∩ Q = L := by
    rcases rank_gap_forces_equal F r mono hL hAQ hQ hh Finset.inter_subset_right hr with hx | hx
    · exact hx
    · exact False.elim (hnQ (hx ▸ Finset.inter_subset_left))
  refine ⟨he, Finset.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hhx := Finset.mem_inter.mp hx
    exact he ▸ Finset.mem_inter.mpr ⟨hPA hhx.1, hhx.2⟩
  · intro x hx
    exact Finset.mem_inter.mpr ⟨hLP hx,hLQ hx⟩

theorem card_fiber_le_of_rank_four (F B : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    {C E : Finset α} (hC : C ∈ F) (hr : 4 ≤ r C)
    (hB : ∀ A ∈ B, A ∈ F ∧ C ⊆ A ∧ A \ C ⊆ E) :
    B.card ≤ E.card + 1 := by
  classical
  have ex : ∀ A ∈ B.erase C, (A \ C).Nonempty := by
    intro A hA
    have ha := Finset.mem_erase.mp hA
    have hh := (hB _ ha.2).2.1
    obtain ⟨x,hx,hx'⟩ := Finset.ssubset_iff_of_subset hh |>.mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨hh,Ne.symm ha.1⟩)
    exact ⟨x,Finset.mem_sdiff.mpr ⟨hx,hx'⟩⟩
  have hsmall : (B.erase C).card ≤ E.card := by
    by_cases hne : (B.erase C).Nonempty
    · let x0 := (ex _ hne.choose_spec).choose
      let f (A : Finset α) : α := if h : A ∈ B.erase C then (ex A h).choose else x0
      have hf : ∀ A (hA : A ∈ B.erase C), f A ∈ A \ C := by
        intro A hA
        simp only [f, dif_pos hA]
        exact (ex A hA).choose_spec
      apply Finset.card_le_card_of_injOn f
      · intro A hA
        exact (hB A (Finset.mem_erase.mp hA).2).2.2 (hf A hA)
      · intro A hA A' hA' he
        by_contra hneq
        have h1 := hB A (Finset.mem_erase.mp hA).2
        have h2 := hB A' (Finset.mem_erase.mp hA').2
        have hd := disjoint_excess_of_rank_four F hc r mono top hC h1.1 h2.1 h1.2.1 h2.2.1 hr hneq
        exact Finset.disjoint_left.mp hd (hf A hA) (he.symm ▸ hf A' hA')
    · have hh : B.erase C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hh]
  by_cases h : C ∈ B
  · have := Finset.card_erase_add_one h
    omega
  · have he := Finset.erase_eq_of_notMem h
    rw [he] at hsmall
    omega


theorem pure_y_fiber_le (F : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    {U M P : Finset α} {y : α}
    (hU : ∀ A ∈ F, A ⊆ U) (hP : P ∈ F) (hPM : P ⊆ M)
    (hp : 3 ≤ r P) (hy : y ∈ U \ M) :
    (F.filter (fun A => y ∈ A ∧ A ∩ M = P)).card ≤ (U \ M).card := by
  classical
  let B := F.filter (fun A => y ∈ A ∧ A ∩ M = P)
  by_cases hB : B.Nonempty
  · have contains : ∀ A ∈ B, insert y P ⊆ A := by
      intro A hA x hx
      have ha := (Finset.mem_filter.mp hA).2
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hp'
      · exact ha.1
      · exact Finset.mem_inter.mp (ha.2.symm ▸ hp') |>.1
    obtain ⟨A,ha⟩ := hB
    obtain ⟨C,hCF,hPC,hmin⟩ := least_of_closed F hc (insert y P)
      ⟨A,(Finset.mem_filter.mp ha).1,contains _ ha⟩
    have hyC := hPC (Finset.mem_insert_self y P)
    have hPsub : P ⊆ C := (Finset.subset_insert y P).trans hPC
    have hynP : y ∉ P := fun h => (Finset.mem_sdiff.mp hy).2 (hPM h)
    have hr : 4 ≤ r C := by
      have hstrict := mono hP hCF ((Finset.ssubset_iff_of_subset hPsub).mpr ⟨y,hyC,hynP⟩)
      omega
    have hbound := card_fiber_le_of_rank_four F B hc r mono top hCF hr
      (E := (U \ M).erase y) (by
        intro D hD
        have hd := Finset.mem_filter.mp hD
        refine ⟨hd.1,hmin D hd.1 (contains D hD),?_⟩
        intro x hx
        have hxx := Finset.mem_sdiff.mp hx
        apply Finset.mem_erase.mpr
        refine ⟨fun h => hxx.2 (h ▸ hyC),Finset.mem_sdiff.mpr ⟨hU D hd.1 hxx.1,?_⟩⟩
        intro hxM
        have hxp : x ∈ P := hd.2.2 ▸ Finset.mem_inter.mpr ⟨hxx.1,hxM⟩
        exact hxx.2 (hPsub hxp))
    exact hbound.trans_eq (Finset.card_erase_add_one hy)
  · have he : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    change B.card ≤ _
    simp [he]

theorem triple_exterior_le (F : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    {U M P Q : Finset α} (hU : ∀ A ∈ F, A ⊆ U) (hnU : U ∉ F)
    (hP : P ∈ F) (hPM : P ⊆ M) (hQM : Q ⊆ M)
    (hp : 3 ≤ r P) (hnQP : ¬ Q ⊆ P) (he : (U \ M).Nonempty) :
    (F.filter (M ⊆ ·)).card ≤ (U \ M).card + 1 ∧
      ∃ y ∈ U \ M, (F.filter (fun A => M ⊆ A ∧ y ∈ A)).card ≤ 1 := by
  classical
  by_cases h : ∃ A ∈ F, M ⊆ A
  · obtain ⟨C,hC,hMC,hmin⟩ := least_of_closed F hc M h
    have hPU : P ⊆ C := hPM.trans hMC
    have hstrict : P ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hPU,
      fun eq => hnQP (eq ▸ hQM.trans hMC)⟩
    have hr : 4 ≤ r C := by have := mono hP hC hstrict; omega
    have hCU := hU C hC
    have hproper : C ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hCU,
      fun eq => hnU (eq ▸ hC)⟩
    obtain ⟨y,hy,hyC⟩ := (Finset.ssubset_iff_of_subset hCU).mp hproper
    have hyM : y ∈ U \ M := Finset.mem_sdiff.mpr ⟨hy,fun ht => hyC (hMC ht)⟩
    refine ⟨?_,⟨y,hyM,?_⟩⟩
    · apply card_fiber_le_of_rank_four F _ hc r mono top hC hr
      intro A hA
      have ha := Finset.mem_filter.mp hA
      refine ⟨ha.1,hmin A ha.1 ha.2,?_⟩
      intro x hx
      have hh := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hU A ha.1 hh.1,fun ht => hh.2 (hMC ht)⟩
    · rw [Finset.card_le_one]
      intro A hA B hB
      by_contra hne
      have hA' := Finset.mem_filter.mp hA
      have hB' := Finset.mem_filter.mp hB
      have hd := disjoint_excess_of_rank_four F hc r mono top hC hA'.1 hB'.1
        (hmin A hA'.1 hA'.2.1) (hmin B hB'.1 hB'.2.1) hr hne
      exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mpr ⟨hA'.2.2,hyC⟩)
        (Finset.mem_sdiff.mpr ⟨hB'.2.2,hyC⟩)
  · have hx : (F.filter (M ⊆ ·)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hA
      have ha := Finset.mem_filter.mp hA
      exact h ⟨A,ha.1,ha.2⟩
    obtain ⟨y,hy⟩ := he
    refine ⟨by simp [hx],⟨y,hy,?_⟩⟩
    have hs : F.filter (fun A => M ⊆ A ∧ y ∈ A) ⊆ F.filter (M ⊆ ·) := by
      intro A hA
      have ha := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨ha.1,ha.2.1⟩
    have := Finset.card_le_card hs
    rw [hx] at this
    exact this.trans (by simp)


abbrev noLine (L₁ L₂ L₃ A : Finset α) :=
  ¬ L₁ ⊆ A ∧ ¬ L₂ ⊆ A ∧ ¬ L₃ ⊆ A

theorem no_line_inter_card_le (F : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    {L K A : Finset α}
    (hzero : ∅ ∈ F) (hL : L ∈ F) (hA : A ∈ F) (hKL : K ⊆ L)
    (single : ∀ x ∈ K, {x} ∈ F) (hr : r L = 2) (hnL : ¬ L ⊆ A) :
    (K ∩ A).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  have hx' := Finset.mem_inter.mp hx
  have hy' := Finset.mem_inter.mp hy
  have hxL := hKL hx'.1
  have hyL := hKL hy'.1
  have hxF := single x hx'.1
  have hsubL : {x} ⊆ L := Finset.singleton_subset_iff.mpr hxL
  have hsubA : {x} ⊆ A := Finset.singleton_subset_iff.mpr hx'.2
  have hrx : 1 ≤ r {x} := by
    have hh : (∅ : Finset α) ⊂ {x} := by simp
    have := mono hzero hxF hh
    omega
  exact hnL (adjoining_private_point F hc r mono hxF hL hA hsubL hsubA hyL hy'.2
    (by simpa using (Ne.symm hne)) (by omega))

theorem private_marginal (F : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    {L₁ L₂ L₃ P₂ P₃ K : Finset α}
    (hzero : ∅ ∈ F) (hL₁ : L₁ ∈ F) (hL₂ : L₂ ∈ F) (hL₃ : L₃ ∈ F)
    (hP₂ : P₂ ∈ F) (hP₃ : P₃ ∈ F)
    (h12 : L₁ ⊆ P₂) (h22 : L₂ ⊆ P₂) (h13 : L₁ ⊆ P₃) (h33 : L₃ ⊆ P₃)
    (hr1 : r L₁ = 2) (hr2 : r P₂ ≤ r L₂ + 1) (hr3 : r P₃ ≤ r L₃ + 1)
    (hK : K ⊆ L₁ \ (L₂ ∪ L₃)) (single : ∀ x ∈ K, {x} ∈ F)
    (hf : ∀ x ∈ K, F.card ≤ 2 * (F.filter (x ∈ ·)).card) :
    K.card * F.card ≤
      2 * (K.card * (F.filter (L₁ ⊆ ·)).card + (F.filter (noLine L₁ L₂ L₃)).card) := by
  classical
  have pointSum : (∑ x ∈ K, (F.filter (x ∈ ·)).card) = ∑ A ∈ F, (K ∩ A).card := by
    calc
      _ = ∑ x ∈ K, ∑ A ∈ F, (if x ∈ A then 1 else 0) := by simp only [Finset.card_filter]
      _ = ∑ A ∈ F, ∑ x ∈ K, (if x ∈ A then 1 else 0) := Finset.sum_comm
      _ = _ := by simp [← Finset.card_filter, Finset.filter_mem_eq_inter]
  have hlow : K.card * F.card ≤ 2 * ∑ x ∈ K, (F.filter (x ∈ ·)).card := by
    rw [Finset.mul_sum]
    simpa using (Finset.sum_le_sum hf)
  rw [pointSum] at hlow
  have hup : (∑ A ∈ F, (K ∩ A).card) ≤
      K.card * (F.filter (L₁ ⊆ ·)).card + (F.filter (noLine L₁ L₂ L₃)).card := by
    calc
      _ ≤ ∑ A ∈ F, ((if L₁ ⊆ A then K.card else 0) +
          (if noLine L₁ L₂ L₃ A then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro A hA
        by_cases h1 : L₁ ⊆ A
        · simpa [h1,noLine] using Finset.card_le_card (Finset.inter_subset_left (s₁ := K) (s₂ := A))
        · have one := no_line_inter_card_le F hc r mono hzero hL₁ hA
                (fun _ hx => (Finset.mem_sdiff.mp (hK hx)).1) single hr1 h1
          by_cases hn : noLine L₁ L₂ L₃ A
          · obtain ⟨_, h2, h3⟩ := hn
            simpa [noLine,h1,h2,h3] using one
          · simp only [h1,hn,if_false,Nat.add_zero,nonpos_iff_eq_zero,Finset.card_eq_zero]
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have hx' := Finset.mem_inter.mp hx
            have hp := Finset.mem_sdiff.mp (hK hx'.1)
            have hnx2 : x ∉ L₂ := fun hh => hp.2 (Finset.mem_union_left _ hh)
            have hnx3 : x ∉ L₃ := fun hh => hp.2 (Finset.mem_union_right _ hh)
            apply hn
            refine ⟨h1, ?_, ?_⟩
            · intro h2
              exact h1 (h12.trans (adjoining_private_point F hc r mono hL₂ hP₂ hA h22 h2
                (h12 hp.1) hx'.2 hnx2 hr2))
            · intro h3
              exact h1 (h13.trans (adjoining_private_point F hc r mono hL₃ hP₃ hA h33 h3
                (h13 hp.1) hx'.2 hnx3 hr3))
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          ← Finset.card_filter]
        simp [Nat.mul_comm]
  exact hlow.trans (Nat.mul_le_mul_left 2 hup)


abbrev purePair (A B C S : Finset α) := A ⊆ S ∧ B ⊆ S ∧ ¬ C ⊆ S
abbrev triple (A B C S : Finset α) := A ⊆ S ∧ B ⊆ S ∧ C ⊆ S

theorem three_count (F : Finset (Finset α)) (A B C : Finset α) :
    (F.filter (A ⊆ ·)).card + (F.filter (B ⊆ ·)).card + (F.filter (C ⊆ ·)).card +
      (F.filter (noLine A B C)).card =
    F.card + (F.filter (purePair A B C)).card + (F.filter (purePair B C A)).card +
      (F.filter (purePair C A B)).card + (F.filter (triple A B C)).card +
      (F.filter (triple A B C)).card := by
  classical
  have hs : (∑ _ ∈ F, (1 : ℕ)) = F.card := by simp
  nth_rw 1 [← hs]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  by_cases a : A ⊆ X <;> by_cases b : B ⊆ X <;> by_cases c : C ⊆ X <;>
      simp [a,b,c,noLine,purePair,triple]

theorem card_le_distinct_singletons (s : Finset α) (B : Finset (Finset α))
    (h0 : ∅ ∈ B) (hs : ∀ x ∈ s, {x} ∈ B) : s.card + 1 ≤ B.card := by
  classical
  let S := s.image (fun x => ({x} : Finset α))
  have hS : S.card = s.card := Finset.card_image_of_injective _ (by simp [Function.Injective])
  have hne : ∅ ∉ S := by simp [S]
  have hsub : insert ∅ S ⊆ B := by
    intro v hv
    rcases Finset.mem_insert.mp hv with he | he
    · exact he ▸ h0
    · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp he
      exact he ▸ hs x hx
  rw [← hS, ← Finset.card_insert_of_notMem hne]
  exact Finset.card_le_card hsub

theorem disjoint_bucket_frequency (F : Finset (Finset α)) (A B C : Finset α) (y : α) :
    (F.filter (y ∈ ·)).card +
      (F.filter (purePair A B C)).card + (F.filter (purePair B C A)).card +
      (F.filter (purePair C A B)).card + (F.filter (triple A B C)).card +
      (F.filter (fun X => noLine A B C X ∧ y ∉ X)).card ≤
    F.card + (F.filter (fun X => purePair A B C X ∧ y ∈ X)).card +
      (F.filter (fun X => purePair B C A X ∧ y ∈ X)).card +
      (F.filter (fun X => purePair C A B X ∧ y ∈ X)).card +
      (F.filter (fun X => triple A B C X ∧ y ∈ X)).card := by
  classical
  have hs : (∑ _ ∈ F, (1 : ℕ)) = F.card := by simp
  nth_rw 1 [← hs]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro X _
  by_cases a : A ⊆ X <;> by_cases b : B ⊆ X <;> by_cases c : C ⊆ X <;> by_cases hy : y ∈ X <;>
      simp [a,b,c,hy,noLine,purePair,triple]


theorem plane_from_lines (F : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    {L K P A : Finset α} (hL : L ∈ F) (hP : P ∈ F) (hA : A ∈ F)
    (hLP : L ⊆ P) (hKP : K ⊆ P) (hLA : L ⊆ A) (hKA : K ⊆ A)
    (hne : ¬ K ⊆ L) (hr : r P ≤ r L + 1) : P ⊆ A := by
  obtain ⟨x,hx,hxl⟩ := Finset.not_subset.mp hne
  exact adjoining_private_point F hc r mono hL hP hA hLP hLA (hKP hx) (hKA hx) hxl hr

theorem pure_trace_three (F : Finset (Finset α)) (hc : InterClosed F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    {L K P Q R A : Finset α}
    (hL : L ∈ F) (hK : K ∈ F) (hP : P ∈ F) (hQ : Q ∈ F) (hR : R ∈ F) (hA : A ∈ F)
    (hLP : L ⊆ P) (hKP : K ⊆ P) (hLQ : L ⊆ Q) (hKR : K ⊆ R)
    (hPA : P ⊆ A) (hnQ : ¬ Q ⊆ A) (hnR : ¬ R ⊆ A)
    (hrQ : r Q ≤ r L + 1) (hrR : r R ≤ r K + 1) :
    A ∩ (P ∪ Q ∪ R) = P := by
  have hAQ := (pure_trace_pairwise F hc r mono hL hP hQ hA hLP hLQ hPA hnQ hrQ).1
  have hAR := (pure_trace_pairwise F hc r mono hK hP hR hA hKP hKR hPA hnR hrR).1
  ext x
  simp only [Finset.mem_inter,Finset.mem_union]
  constructor
  · rintro ⟨hxa,(hp | hq) | hr⟩
    · exact hp
    · exact hLP (hAQ ▸ Finset.mem_inter.mpr ⟨hxa,hq⟩)
    · exact hKP (hAR ▸ Finset.mem_inter.mpr ⟨hxa,hr⟩)
  · intro h
    exact ⟨hPA h,Or.inl (Or.inl h)⟩

theorem scalarCore
    (f R S J u e n k₁ k₂ k₃ g₁ g₂ g₃ : ℝ)
    (h1 : 3 ≤ k₁) (h2 : 3 ≤ k₂) (h3 : 3 ≤ k₃)
    (hR : u + 1 ≤ R) (he : e ≤ n - u)
    (hm1 : k₁ * f ≤ 2 * (k₁ * g₁ + R))
    (hm2 : k₂ * f ≤ 2 * (k₂ * g₂ + R))
    (hm3 : k₃ * f ≤ 2 * (k₃ * g₃ + R))
    (hsum : g₁ + g₂ + g₃ + R = f + S + 2 * J)
    (hJ : J ≤ e + 1) (hS : S ≤ f / 2 - J + 3 * e - u) :
    (6 - (1/k₁ + 1/k₂ + 1/k₃)) * u ≤ 4 * n + (1/k₁ + 1/k₂ + 1/k₃) := by
  have hp₁ : 0 < k₁ := by linarith
  have hp₂ : 0 < k₂ := by linarith
  have hp₃ : 0 < k₃ := by linarith
  have H (k g : ℝ) (hk : 0 < k) (m : k * f ≤ 2 * (k * g + R)) :
      f / 2 ≤ g + R / k := by
    calc
      _ ≤ (g*k+R)/k := (le_div_iff₀ hk).mpr (by nlinarith)
      _ = _ := by field_simp
  let η := 1/k₁ + 1/k₂ + 1/k₃
  have hη : η ≤ 1 := by
    have hη₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) h1
    have hη₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) h2
    have hη₃ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) h3
    dsimp [η]
    linarith
  have lim : (1-η)*R + u ≤ J + 3*e := by
    dsimp [η]
    simp only [div_eq_mul_inv,one_mul] at *
    nlinarith [H k₁ g₁ hp₁ hm1,H k₂ g₂ hp₂ hm2,H k₃ g₃ hp₃ hm3]
  have hu : (1-η)*(u+1) ≤ (1-η)*R :=
    mul_le_mul_of_nonneg_left hR (by linarith)
  change (6-η)*u ≤ 4*n + η
  nlinarith


theorem arithmeticLower (f R S J k₁ k₂ k₃ g₁ g₂ g₃ : ℝ)
    (h1 : 3 ≤ k₁) (h2 : 3 ≤ k₂) (h3 : 3 ≤ k₃)
    (hm1 : k₁ * f ≤ 2 * (k₁ * g₁ + R))
    (hm2 : k₂ * f ≤ 2 * (k₂ * g₂ + R))
    (hm3 : k₃ * f ≤ 2 * (k₃ * g₃ + R))
    (hsum : g₁ + g₂ + g₃ + R = f + S + 2 * J) (hR : 0 ≤ R) :
    f / 2 ≤ S + 2 * J := by
  have hp₁ : 0 < k₁ := by linarith
  have hp₂ : 0 < k₂ := by linarith
  have hp₃ : 0 < k₃ := by linarith
  have H (k g : ℝ) (hk : 0 < k) (m : k * f ≤ 2 * (k * g + R)) :
      f / 2 ≤ g + R / k := by
    calc
      _ ≤ (g*k+R)/k := (le_div_iff₀ hk).mpr (by nlinarith)
      _ = _ := by field_simp
  have hη : 1/k₁ + 1/k₂ + 1/k₃ ≤ 1 := by
    have hη₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) h1
    have hη₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) h2
    have hη₃ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) h3
    linarith
  have h := mul_nonneg (sub_nonneg.mpr hη) hR
  simp only [div_eq_mul_inv,one_mul] at *
  nlinarith [H k₁ g₁ hp₁ hm1,H k₂ g₂ hp₂ hm2,H k₃ g₃ hp₃ hm3]

theorem three_distinct_pair_planes_no_cutoff
    (F : Finset (Finset α)) (U L₁ L₂ L₃ P₁₂ P₂₃ P₃₁ : Finset α)
    (r : Finset α → ℕ) (hc : InterClosed F)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    (hU : ∀ A ∈ F, A ⊆ U) (hnU : U ∉ F) (hzero : ∅ ∈ F)
    (freq : ∀ x ∈ U, F.card ≤ 2 * (F.filter (x ∈ ·)).card)
    (h1 : L₁ ∈ F) (h2 : L₂ ∈ F) (h3 : L₃ ∈ F)
    (p12 : P₁₂ ∈ F) (p23 : P₂₃ ∈ F) (p31 : P₃₁ ∈ F)
    (hr1 : r L₁ = 2) (hr2 : r L₂ = 2) (hr3 : r L₃ = 2)
    (hr12 : r P₁₂ = 3) (hr23 : r P₂₃ = 3) (hr31 : r P₃₁ = 3)
    (h112 : L₁ ⊆ P₁₂) (h212 : L₂ ⊆ P₁₂)
    (h223 : L₂ ⊆ P₂₃) (h323 : L₃ ⊆ P₂₃)
    (h331 : L₃ ⊆ P₃₁) (h131 : L₁ ⊆ P₃₁)
    (hne : P₂₃ ≠ P₁₂)
    (single : ∀ x ∈ L₁ ∪ L₂ ∪ L₃, {x} ∈ F)
    (k1 : 3 ≤ (L₁ \ (L₂ ∪ L₃)).card)
    (k2 : 3 ≤ (L₂ \ (L₃ ∪ L₁)).card)
    (k3 : 3 ≤ (L₃ \ (L₁ ∪ L₂)).card) :
    let u : ℝ := (L₁ ∪ L₂ ∪ L₃).card
    let η : ℝ := 1/(L₁ \ (L₂ ∪ L₃)).card + 1/(L₂ \ (L₃ ∪ L₁)).card +
      1/(L₃ \ (L₁ ∪ L₂)).card
    (6-η)*u ≤ 4*U.card+η := by
  classical
  dsimp
  let U₀ := L₁ ∪ L₂ ∪ L₃
  let M := P₁₂ ∪ P₂₃ ∪ P₃₁
  let K₁ := L₁ \ (L₂ ∪ L₃)
  let K₂ := L₂ \ (L₃ ∪ L₁)
  let K₃ := L₃ \ (L₁ ∪ L₂)
  let R := F.filter (noLine L₁ L₂ L₃)
  let S₁₂ := F.filter (purePair L₁ L₂ L₃)
  let S₂₃ := F.filter (purePair L₂ L₃ L₁)
  let S₃₁ := F.filter (purePair L₃ L₁ L₂)
  let J := F.filter (triple L₁ L₂ L₃)
  have hK₁ : K₁ ⊆ U₀ := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1)
  have hK₂ : K₂ ⊆ U₀ := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
  have hK₃ : K₃ ⊆ U₀ := fun _ h => Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1
  have hUM : U₀ ⊆ M := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (h112 h))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (h212 h))
    · exact Finset.mem_union_right _ (h331 h)
  have hMU : M ⊆ U := Finset.union_subset (Finset.union_subset (hU _ p12) (hU _ p23)) (hU _ p31)
  have kn₁ : ¬ L₁ ⊆ L₂ ∧ ¬ L₁ ⊆ L₃ := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < K₁.card by change 0 < (L₁ \ (L₂ ∪ L₃)).card; omega)
    have h := Finset.mem_sdiff.mp hx
    exact ⟨fun hh => h.2 (Finset.mem_union_left _ (hh h.1)),
      fun hh => h.2 (Finset.mem_union_right _ (hh h.1))⟩
  have kn₂ : ¬ L₂ ⊆ L₃ ∧ ¬ L₂ ⊆ L₁ := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < K₂.card by change 0 < (L₂ \ (L₃ ∪ L₁)).card; omega)
    have h := Finset.mem_sdiff.mp hx
    exact ⟨fun hh => h.2 (Finset.mem_union_left _ (hh h.1)),
      fun hh => h.2 (Finset.mem_union_right _ (hh h.1))⟩
  have kn₃ : ¬ L₃ ⊆ L₁ ∧ ¬ L₃ ⊆ L₂ := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < K₃.card by change 0 < (L₃ \ (L₁ ∪ L₂)).card; omega)
    have h := Finset.mem_sdiff.mp hx
    exact ⟨fun hh => h.2 (Finset.mem_union_left _ (hh h.1)),
      fun hh => h.2 (Finset.mem_union_right _ (hh h.1))⟩
  have contain12 {A} (hA : A ∈ F) (ha : L₁ ⊆ A) (hb : L₂ ⊆ A) : P₁₂ ⊆ A :=
    plane_from_lines F hc r mono h1 p12 hA h112 h212 ha hb kn₂.2 (by omega)
  have contain23 {A} (hA : A ∈ F) (ha : L₂ ⊆ A) (hb : L₃ ⊆ A) : P₂₃ ⊆ A :=
    plane_from_lines F hc r mono h2 p23 hA h223 h323 ha hb kn₃.2 (by omega)
  have contain31 {A} (hA : A ∈ F) (ha : L₃ ⊆ A) (hb : L₁ ⊆ A) : P₃₁ ⊆ A :=
    plane_from_lines F hc r mono h3 p31 hA h331 h131 ha hb kn₁.2 (by omega)
  have trace12 : ∀ A ∈ S₁₂, A ∩ M = P₁₂ := by
    intro A hA
    obtain ⟨ha,hb,hc',hn⟩ := Finset.mem_filter.mp hA
    simpa [M,union_comm,union_left_comm,union_assoc] using
      pure_trace_three F hc r mono h2 h1 p12 p23 p31 ha h212 h112 h223 h131
        (contain12 ha hb hc') (fun h => hn (h323.trans h)) (fun h => hn (h331.trans h))
        (by omega) (by omega)
  have trace23 : ∀ A ∈ S₂₃, A ∩ M = P₂₃ := by
    intro A hA
    obtain ⟨ha,hb,hc',hn⟩ := Finset.mem_filter.mp hA
    simpa [M,union_comm,union_left_comm,union_assoc] using
      pure_trace_three F hc r mono h3 h2 p23 p31 p12 ha h323 h223 h331 h212
        (contain23 ha hb hc') (fun h => hn (h131.trans h)) (fun h => hn (h112.trans h))
        (by omega) (by omega)
  have trace31 : ∀ A ∈ S₃₁, A ∩ M = P₃₁ := by
    intro A hA
    obtain ⟨ha,hb,hc',hn⟩ := Finset.mem_filter.mp hA
    simpa [M,union_comm,union_left_comm,union_assoc] using
      pure_trace_three F hc r mono h1 h3 p31 p12 p23 ha h131 h331 h112 h323
        (contain31 ha hb hc') (fun h => hn (h212.trans h)) (fun h => hn (h223.trans h))
        (by omega) (by omega)
  have hJ' : J = F.filter (M ⊆ ·) := by
    ext A
    simp only [J,Finset.mem_filter]
    exact and_congr_right_iff.mpr fun ha => ⟨
      fun ⟨a,b,c⟩ => Finset.union_subset
        (Finset.union_subset (contain12 ha a b) (contain23 ha b c)) (contain31 ha c a),
      fun h => ⟨h112.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans h)),
        h212.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans h)),
        h331.trans (Finset.subset_union_right.trans h)⟩⟩
  have hsz₁ : 3 ≤ L₁.card := k1.trans (Finset.card_le_card Finset.sdiff_subset)
  have hsz₂ : 3 ≤ L₂.card := k2.trans (Finset.card_le_card Finset.sdiff_subset)
  have hsz₃ : 3 ≤ L₃.card := k3.trans (Finset.card_le_card Finset.sdiff_subset)
  have belong (A : Finset α) (hA : A ∈ F) (hh : A.card ≤ 1) : A ∈ R := by
    refine Finset.mem_filter.mpr ⟨hA, ?_⟩
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    all_goals have := Finset.card_le_card h; omega
  have h0R : ∅ ∈ R := belong _ hzero (by simp)
  have hsR : ∀ x ∈ U₀, {x} ∈ R := fun x hx => belong _ (single x hx) (by simp)
  have hR := card_le_distinct_singletons U₀ R h0R hsR
  have m₁ : K₁.card * F.card ≤ 2 * (K₁.card * (F.filter (L₁ ⊆ ·)).card + R.card) :=
    private_marginal F hc r mono hzero h1 h2 h3 p12 p31 h112 h212 h131 h331 hr1
      (by omega) (by omega) Finset.Subset.rfl (fun x hx => single x (hK₁ hx))
      (fun x hx => freq x (hMU (hUM (hK₁ hx))))
  have m₂ : K₂.card * F.card ≤ 2 * (K₂.card * (F.filter (L₂ ⊆ ·)).card + R.card) := by
    simpa [R,noLine,and_assoc,and_left_comm,and_comm] using
      private_marginal F hc r mono hzero h2 h3 h1 p23 p12 h223 h323 h212 h112 hr2
        (by omega) (by omega) (K := K₂) Finset.Subset.rfl (fun x hx => single x (hK₂ hx))
        (fun x hx => freq x (hMU (hUM (hK₂ hx))))
  have m₃ : K₃.card * F.card ≤ 2 * (K₃.card * (F.filter (L₃ ⊆ ·)).card + R.card) := by
    simpa [R,noLine,and_assoc,and_left_comm,and_comm] using
      private_marginal F hc r mono hzero h3 h1 h2 p31 p23 h331 h131 h323 h223 hr3
        (by omega) (by omega) (K := K₃) Finset.Subset.rfl (fun x hx => single x (hK₃ hx))
        (fun x hx => freq x (hMU (hUM (hK₃ hx))))
  have hcnt := three_count F L₁ L₂ L₃
  change (F.filter (L₁ ⊆ ·)).card + (F.filter (L₂ ⊆ ·)).card +
    (F.filter (L₃ ⊆ ·)).card + R.card =
    F.card + S₁₂.card + S₂₃.card + S₃₁.card + J.card + J.card at hcnt
  have cntR : ((F.filter (L₁ ⊆ ·)).card : ℝ) + (F.filter (L₂ ⊆ ·)).card +
      (F.filter (L₃ ⊆ ·)).card + R.card =
      (F.card : ℝ) + (S₁₂.card + S₂₃.card + S₃₁.card : ℕ) + 2 * J.card := by
    exact_mod_cast (by omega : (F.filter (L₁ ⊆ ·)).card + (F.filter (L₂ ⊆ ·)).card +
      (F.filter (L₃ ⊆ ·)).card + R.card = F.card + (S₁₂.card + S₂₃.card + S₃₁.card) + 2*J.card)
  have he : (U \ M).Nonempty := by
    by_contra hn
    have hEQ : M = U := Finset.Subset.antisymm hMU
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hn))
    have hJZ : J.card = 0 := by
      rw [hJ',hEQ]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨hAf,hUA⟩ := Finset.mem_filter.mp hA
      exact hnU ((Finset.Subset.antisymm (hU A hAf) hUA) ▸ hAf)
    have small' (S : Finset (Finset α)) (P : Finset α) (hh : S ⊆ F)
        (tr : ∀ A ∈ S, A ∩ M = P) : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro A ha B hb
      have hAA := Finset.inter_eq_left.mpr (hEQ.symm ▸ hU A (hh ha))
      have hBB := Finset.inter_eq_left.mpr (hEQ.symm ▸ hU B (hh hb))
      exact (hAA.symm.trans (tr A ha)).trans ((hBB.symm.trans (tr B hb)).symm)
    have s12 := small' S₁₂ P₁₂ (Finset.filter_subset _ _) trace12
    have s23 := small' S₂₃ P₂₃ (Finset.filter_subset _ _) trace23
    have s31 := small' S₃₁ P₃₁ (Finset.filter_subset _ _) trace31
    have dis : Disjoint K₁ K₂ := by
      rw [Finset.disjoint_left]
      intro x ha hb
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hb).1)
    have huu := Finset.card_le_card (Finset.union_subset hK₁ hK₂)
    rw [Finset.card_union_of_disjoint dis] at huu
    have rf : R.card ≤ F.card := Finset.card_le_card (Finset.filter_subset _ _)
    have lower := arithmeticLower F.card R.card (S₁₂.card + S₂₃.card + S₃₁.card : ℕ) J.card
      K₁.card K₂.card K₃.card _ _ _ (by exact_mod_cast k1) (by exact_mod_cast k2)
      (by exact_mod_cast k3) (by exact_mod_cast m₁) (by exact_mod_cast m₂)
      (by exact_mod_cast m₃) cntR (by positivity)
    have lowNat : F.card ≤ 2 * ((S₁₂.card + S₂₃.card + S₃₁.card) + 2*J.card) := by
      push_cast at lower
      exact_mod_cast (by push_cast; linarith : (F.card : ℝ) ≤
        2 * ((S₁₂.card + S₂₃.card + S₃₁.card : ℕ) + 2*(J.card : ℝ)))
    have kk₁ : 3 ≤ K₁.card := k1
    have kk₂ : 3 ≤ K₂.card := k2
    omega
  have hnP : ¬ P₂₃ ⊆ P₁₂ := by
    intro h
    have hh := mono p23 p12 (Finset.ssubset_iff_subset_ne.mpr ⟨h,hne⟩)
    omega
  obtain ⟨hJ, y,hy,hjy⟩ := triple_exterior_le F hc r mono top hU hnU p12
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left) (by omega) hnP he
  rw [← hJ'] at hJ
  have hJy : (F.filter (fun A => triple L₁ L₂ L₃ A ∧ y ∈ A)).card ≤ 1 := by
    have eq : F.filter (fun A => triple L₁ L₂ L₃ A ∧ y ∈ A) =
        (F.filter (M ⊆ ·)).filter (y ∈ ·) := by
      rw [← hJ']
      ext A
      simp [J,and_assoc]
    rw [eq, Finset.filter_filter]
    exact hjy
  have avoid : U₀.card + 1 ≤ (F.filter (fun A => noLine L₁ L₂ L₃ A ∧ y ∉ A)).card := by
    apply card_le_distinct_singletons
    · exact Finset.mem_filter.mpr ⟨hzero, (Finset.mem_filter.mp h0R).2, by simp⟩
    · intro x hx
      have hxx := Finset.mem_filter.mp (hsR x hx)
      exact Finset.mem_filter.mpr ⟨hxx.1,hxx.2, by
        simp only [Finset.mem_singleton]
        intro eq
        exact (Finset.mem_sdiff.mp hy).2 (eq ▸ hUM hx)⟩
  have pure_le (P : Finset α) (S : Finset (Finset α)) (hP' : P ∈ F) (hpm : P ⊆ M)
      (hrp : 3 ≤ r P) (hs : S ⊆ F) (tr : ∀ A ∈ S, A ∩ M = P) :
      (S.filter (y ∈ ·)).card ≤ (U \ M).card := by
    apply le_trans (Finset.card_le_card ?_) (pure_y_fiber_le F hc r mono top hU hP' hpm hrp hy)
    intro A hA
    obtain ⟨ha,hy'⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨hs ha,hy',tr A ha⟩
  have hS12 := pure_le P₁₂ S₁₂ p12 (Finset.subset_union_left.trans Finset.subset_union_left)
    (by omega) (Finset.filter_subset _ _) trace12
  have hS23 := pure_le P₂₃ S₂₃ p23 (Finset.subset_union_right.trans Finset.subset_union_left)
    (by omega) (Finset.filter_subset _ _) trace23
  have hS31 := pure_le P₃₁ S₃₁ p31 Finset.subset_union_right
    (by omega) (Finset.filter_subset _ _) trace31
  rw [Finset.filter_filter] at hS12 hS23 hS31
  have hyf := freq y (Finset.mem_sdiff.mp hy).1
  have yf := disjoint_bucket_frequency F L₁ L₂ L₃ y
  change _ + S₁₂.card + S₂₃.card + S₃₁.card + J.card + _ ≤ _ at yf
  have hS : (S₁₂.card + S₂₃.card + S₃₁.card : ℝ) ≤
      (F.card : ℝ)/2 - J.card + 3*(U \ M).card - U₀.card := by
    have natineq : 2*(S₁₂.card+S₂₃.card+S₃₁.card)+2*J.card+2*U₀.card ≤
        F.card+6*(U \ M).card := by omega
    have hh : (2*(S₁₂.card+S₂₃.card+S₃₁.card)+2*J.card+2*U₀.card : ℝ) ≤
        F.card+6*(U \ M).card := by exact_mod_cast natineq
    linarith
  have ed : ((U \ M).card : ℝ) ≤ U.card - U₀.card := by
    have eq := Finset.card_sdiff_add_card_eq_card hMU
    have le := Finset.card_le_card hUM
    have hi : (U \ M).card + U₀.card ≤ U.card := by omega
    have hi' : ((U \ M).card : ℝ) + U₀.card ≤ U.card := by exact_mod_cast hi
    linarith
  apply scalarCore F.card R.card (S₁₂.card + S₂₃.card + S₃₁.card : ℕ) J.card U₀.card
    (U \ M).card U.card K₁.card K₂.card K₃.card _ _ _ (by exact_mod_cast k1)
    (by exact_mod_cast k2) (by exact_mod_cast k3) (by exact_mod_cast hR) ed
    (by exact_mod_cast m₁) (by exact_mod_cast m₂) (by exact_mod_cast m₃)
    cntR (by exact_mod_cast hJ)
  push_cast
  exact hS

#print axioms least_of_closed
#print axioms adjoining_private_point
#print axioms disjoint_excess_of_rank_four
#print axioms pure_trace_pairwise
#print axioms card_fiber_le_of_rank_four
#print axioms pure_y_fiber_le
#print axioms triple_exterior_le
#print axioms private_marginal
#print axioms three_distinct_pair_planes_no_cutoff
end FranklThreePlaneCore
