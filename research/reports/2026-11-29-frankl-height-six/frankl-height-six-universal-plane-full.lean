import Mathlib

open Finset
namespace FranklUniversalPlaneBase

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


end FranklUniversalPlaneBase


open Finset
namespace FranklUniversalPlane
open FranklUniversalPlaneBase
variable {α : Type*} [DecidableEq α]

variable (F : Finset (Finset α)) (hc : InterClosed F) (r : Finset α → ℕ)
variable (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)

include hc mono in
theorem greedy_generators_from {S A C : Finset α}
    (hs : S ⊆ A) (hA : A ∈ F) (hC : C ∈ F) (hCA : C ⊆ A) :
    ∃ T ⊆ S, T.card ≤ r A - r C ∧
      ∀ D ∈ F, C ⊆ D → T ⊆ D → S ⊆ D := by
  classical
  by_cases hsC : S ⊆ C
  · exact ⟨∅,Finset.empty_subset _,by simp,fun _ _ hCD _ => hsC.trans hCD⟩
  · obtain ⟨x,hxs,hxC⟩ := Finset.not_subset.mp hsC
    have hex : insert x C ⊆ A := Finset.insert_subset_iff.mpr ⟨hs hxs,hCA⟩
    obtain ⟨C',hC',hins,hmin⟩ := least_of_closed F hc (insert x C) ⟨A,hA,hex⟩
    have hCC' : C ⊆ C' := (Finset.subset_insert _ _).trans hins
    have hxC' : x ∈ C' := hins (Finset.mem_insert_self _ _)
    have hC'A := hmin A hA hex
    have hlt : r C < r C' :=
      mono hC hC' ((Finset.ssubset_iff_of_subset hCC').mpr ⟨x,hxC',hxC⟩)
    have hle : r C' ≤ r A := by
      rcases eq_or_ne C' A with h | h
      · simp [h]
      · exact (mono hC' hA (Finset.ssubset_iff_subset_ne.mpr ⟨hC'A,h⟩)).le
    obtain ⟨T,hTS,hTc,hT⟩ := greedy_generators_from hs hA hC' hC'A
    refine ⟨insert x T,Finset.insert_subset_iff.mpr ⟨hxs,hTS⟩,?_,?_⟩
    · have h := Finset.card_insert_le x T
      omega
    · intro D hD hCD hTD
      have hsD : insert x C ⊆ D :=
        Finset.insert_subset_iff.mpr ⟨hTD (Finset.mem_insert_self _ _),hCD⟩
      exact hT D hD (hmin D hD hsD) ((Finset.subset_insert x T).trans hTD)
termination_by r A - r C

include hc mono in
theorem greedy_generators {S A : Finset α}
    (h0 : ∅ ∈ F) (hA : A ∈ F) (hs : S ⊆ A) :
    ∃ T ⊆ S, T.card ≤ r A ∧ ∀ D ∈ F, T ⊆ D → S ⊆ D := by
  obtain ⟨T,hT,hc',hgen⟩ := greedy_generators_from F hc r mono hs hA h0 (Finset.empty_subset _)
  exact ⟨T,hT,hc'.trans (Nat.sub_le _ _),fun D hD hTD => hgen D hD (Finset.empty_subset _) hTD⟩

include hc mono in
theorem four_basis_from {E B C : Finset α} :
    B ⊆ E → C ∈ F → B ⊆ C → B.card ≤ 3 → B.card ≤ r C →
    (∀ D ∈ F, B ⊆ D → C ⊆ D) →
    (∀ T ⊆ E, T.card ≤ 3 → ∃ D ∈ F, T ⊆ D ∧ r D ≤ 3) →
    (∀ D ∈ F, r D ≤ 3 → ¬ E ⊆ D) →
    ∃ T ⊆ E, T.card = 4 ∧ ∀ D ∈ F, T ⊆ D → 4 ≤ r D := by
  intro hBE hC hBC hB hBr hleast hsmall hnocover
  classical
  have hrC : r C ≤ 3 := by
    obtain ⟨D,hD,hBD,hrD⟩ := hsmall B hBE hB
    have hcD := hleast D hD hBD
    rcases eq_or_ne C D with h | h
    · simpa [h] using hrD
    · exact (mono hC hD (Finset.ssubset_iff_subset_ne.mpr ⟨hcD,h⟩)).le.trans hrD
  obtain ⟨x,hxE,hxC⟩ := Finset.not_subset.mp (hnocover C hC hrC)
  have hxB : x ∉ B := fun h => hxC (hBC h)
  have hIBE : insert x B ⊆ E := Finset.insert_subset_iff.mpr ⟨hxE,hBE⟩
  have hcard : (insert x B).card = B.card + 1 := Finset.card_insert_of_notMem hxB
  by_cases hB3 : B.card = 3
  · refine ⟨insert x B,hIBE,by omega,?_⟩
    intro D hD hID
    have hCD := hleast D hD ((Finset.subset_insert x B).trans hID)
    have hlt := mono hC hD ((Finset.ssubset_iff_of_subset hCD).mpr
      ⟨x,hID (Finset.mem_insert_self x B),hxC⟩)
    omega
  · obtain ⟨A,hA,hIA,_⟩ := hsmall (insert x B) hIBE (by omega)
    obtain ⟨D,hD,hID,hmin⟩ := least_of_closed F hc (insert x B) ⟨A,hA,hIA⟩
    have hCD := hleast D hD ((Finset.subset_insert x B).trans hID)
    have hlt := mono hC hD ((Finset.ssubset_iff_of_subset hCD).mpr
      ⟨x,hID (Finset.mem_insert_self x B),hxC⟩)
    exact four_basis_from hIBE hD hID (by omega) (by omega) hmin hsmall hnocover
termination_by 3 - B.card

include hc mono in
theorem four_basis {E : Finset α} (h0 : ∅ ∈ F)
    (hsmall : ∀ T ⊆ E, T.card ≤ 3 → ∃ D ∈ F, T ⊆ D ∧ r D ≤ 3)
    (hnocover : ∀ D ∈ F, r D ≤ 3 → ¬ E ⊆ D) :
    ∃ T ⊆ E, T.card = 4 ∧ ∀ D ∈ F, T ⊆ D → 4 ≤ r D :=
  four_basis_from F hc r mono (Finset.empty_subset _) h0 (Finset.empty_subset _)
    (by simp) (by simp) (fun _ _ _ => Finset.empty_subset _) hsmall hnocover

include hc mono in
theorem proper_basis_subset_rank {E B S C : Finset α}
    (h0 : ∅ ∈ F) (hBE : B ⊆ E) (hB : B.card = 4)
    (hhigh : ∀ D ∈ F, B ⊆ D → 4 ≤ r D)
    (hsmall : ∀ T ⊆ E, T.card ≤ 3 → ∃ D ∈ F, T ⊆ D ∧ r D ≤ 3)
    (hS : S ⊆ B) (hC : C ∈ F) (hsC : S ⊆ C) :
    S.card ≤ r C := by
  by_contra hbad
  obtain ⟨T,hTS,hTc,hgen⟩ := greedy_generators F hc r mono h0 hC hsC
  have hdis : Disjoint T (B \ S) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (hTS hx)
  have hsub : T ∪ (B \ S) ⊆ B :=
    Finset.union_subset (hTS.trans hS) Finset.sdiff_subset
  have hh := Finset.card_sdiff_add_card_eq_card hS
  have hcard : (T ∪ (B \ S)).card ≤ 3 := by
    rw [Finset.card_union_of_disjoint hdis]
    omega
  obtain ⟨D,hD,hTD,hDr⟩ := hsmall _ (hsub.trans hBE) hcard
  have hSD := hgen D hD (Finset.subset_union_left.trans hTD)
  have hBD : B ⊆ D := by
    intro x hx
    by_cases h : x ∈ S
    · exact hSD h
    · exact hTD (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩))
  have := hhigh D hD hBD
  omega


include hc mono in
theorem two_planes_inter_rank
    {B : Finset α} (T : α → Finset α)
    (hB : B.card = 4)
    (rankLower : ∀ {S C}, S ⊆ B → C ∈ F → S ⊆ C → S.card ≤ r C)
    (hT : ∀ i ∈ B, T i ∈ F ∧ r (T i) ≤ 3 ∧ B.erase i ⊆ T i ∧ i ∉ T i)
    {i j : α} (hi : i ∈ B) (hj : j ∈ B) (hne : i ≠ j) :
    r (T i ∩ T j) = 2 := by
  have ti := hT i hi
  have tj := hT j hj
  have hc' := hc ti.1 tj.1
  have sub : (B.erase i).erase j ⊆ T i ∩ T j := by
    intro x hx
    obtain ⟨hxj,hxe⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_inter.mpr ⟨ti.2.2.1 hxe,
      tj.2.2.1 (Finset.mem_erase.mpr ⟨hxj,(Finset.mem_erase.mp hxe).2⟩)⟩
  have lc := rankLower ((Finset.erase_subset j (B.erase i)).trans (Finset.erase_subset i B)) hc' sub
  have hcard := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hne,hj⟩)
  have hcard' := Finset.card_erase_add_one hi
  have uc := mono hc' ti.1 ((Finset.ssubset_iff_of_subset Finset.inter_subset_left).mpr
    ⟨j,ti.2.2.1 (Finset.mem_erase.mpr ⟨Ne.symm hne,hj⟩),
      fun z => tj.2.2.2 (Finset.mem_inter.mp z).2⟩)
  have hri := ti.2.1
  omega

include hc mono in
theorem three_planes_inter_rank
    {B : Finset α} (T : α → Finset α)
    (hB : B.card = 4)
    (rankLower : ∀ {S C}, S ⊆ B → C ∈ F → S ⊆ C → S.card ≤ r C)
    (hT : ∀ i ∈ B, T i ∈ F ∧ r (T i) ≤ 3 ∧ B.erase i ⊆ T i ∧ i ∉ T i)
    {i j k b : α} (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (hb : b ∈ B)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hbi : b ≠ i) (hbj : b ≠ j) (hbk : b ≠ k) :
    r (T i ∩ T j ∩ T k) = 1 ∧ b ∈ T i ∩ T j ∩ T k := by
  have ti := hT i hi
  have tj := hT j hj
  have tk := hT k hk
  have cc := hc ti.1 tj.1
  have ccc := hc cc tk.1
  have hc2 := two_planes_inter_rank F hc r mono T hB rankLower hT hi hj hij
  have bb : b ∈ T i ∩ T j ∩ T k := Finset.mem_inter.mpr ⟨
    Finset.mem_inter.mpr ⟨ti.2.2.1 (Finset.mem_erase.mpr ⟨hbi,hb⟩),
      tj.2.2.1 (Finset.mem_erase.mpr ⟨hbj,hb⟩)⟩,
    tk.2.2.1 (Finset.mem_erase.mpr ⟨hbk,hb⟩)⟩
  have lc := rankLower (Finset.singleton_subset_iff.mpr hb) ccc
    (Finset.singleton_subset_iff.mpr bb)
  have uc := mono ccc cc ((Finset.ssubset_iff_of_subset Finset.inter_subset_left).mpr
    ⟨k,Finset.mem_inter.mpr ⟨ti.2.2.1 (Finset.mem_erase.mpr ⟨hki,hk⟩),
      tj.2.2.1 (Finset.mem_erase.mpr ⟨hkj,hk⟩)⟩,
       fun z => tk.2.2.2 (Finset.mem_inter.mp z).2⟩)
  have hl : 1 ≤ r (T i ∩ T j ∩ T k) := by simpa only [Finset.card_singleton] using lc
  exact ⟨by omega,bb⟩

include hc mono in
theorem rank_one_trace {C : Finset α} (h0 : ∅ ∈ F) (hC : C ∈ F) (hCr : r C = 1) :
    ∀ D ∈ F, D ∩ C = ∅ ∨ D ∩ C = C := by
  intro D hD
  apply rank_gap_forces_equal F r mono h0 (hc hD hC) hC (Finset.empty_subset _) Finset.inter_subset_right
  omega


theorem finite_three_members {S : Finset α} (h : 3 ≤ S.card) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i ≠ j ∧ k ≠ i ∧ k ≠ j := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have h1 := Finset.card_erase_add_one hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (S.erase i).card by omega)
  have h2 := Finset.card_erase_add_one hj
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < ((S.erase i).erase j).card by omega)
  have hj' := Finset.mem_erase.mp hj
  have hk' := Finset.mem_erase.mp hk
  have hk'' := Finset.mem_erase.mp hk'.2
  exact ⟨i,hi,j,hj'.2,k,hk''.2,Ne.symm hj'.1,hk''.1,hk'.1⟩

include hc mono in
theorem atom_cover_from_triples
    {E B : Finset α} (T : α → Finset α)
    (hB : B.card = 4)
    (rankLower : ∀ {S C}, S ⊆ B → C ∈ F → S ⊆ C → S.card ≤ r C)
    (hT : ∀ i ∈ B, T i ∈ F ∧ r (T i) ≤ 3 ∧ B.erase i ⊆ T i ∧ i ∉ T i)
    (hcov : ∀ x ∈ E, 3 ≤ (B.filter (fun i => x ∈ T i)).card) :
    ∃ A : α → Finset α,
      (∀ b ∈ B, A b ∈ F ∧ r (A b) = 1 ∧ b ∈ A b) ∧
      ∀ x ∈ E, ∃ b ∈ B, x ∈ A b := by
  classical
  have chooseT : ∀ b ∈ B, ∃ C ∈ F, {b} ⊆ C := by
    intro b hb
    have cc := Finset.card_erase_add_one hb
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (B.erase b).card by omega)
    have hi' := Finset.mem_erase.mp hi
    have ti := hT i hi'.2
    exact ⟨T i,ti.1,Finset.singleton_subset_iff.mpr
      (ti.2.2.1 (Finset.mem_erase.mpr ⟨Ne.symm hi'.1,hb⟩))⟩
  have closures : ∀ b ∈ B, ∃ C ∈ F, {b} ⊆ C ∧ ∀ D ∈ F, {b} ⊆ D → C ⊆ D :=
    fun b hb => least_of_closed F hc _ (chooseT b hb)
  let A (b : α) : Finset α := if h : b ∈ B then (closures b h).choose else ∅
  have Ac b (hb : b ∈ B) :
      A b ∈ F ∧ b ∈ A b ∧ ∀ D ∈ F, b ∈ D → A b ⊆ D := by
    have hh := (closures b hb).choose_spec
    simpa only [A,dif_pos hb,Finset.singleton_subset_iff] using hh
  have third_exists (i j k : α) (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B)
      (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
      ∃ b ∈ B, b ≠ i ∧ b ≠ j ∧ b ≠ k := by
    have c1 := Finset.card_erase_add_one hi
    have h2 : j ∈ B.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩
    have c2 := Finset.card_erase_add_one h2
    have h3 : k ∈ (B.erase i).erase j := Finset.mem_erase.mpr ⟨hkj,Finset.mem_erase.mpr ⟨hki,hk⟩⟩
    have c3 := Finset.card_erase_add_one h3
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (((B.erase i).erase j).erase k).card by omega)
    obtain ⟨hbk,hrest⟩ := Finset.mem_erase.mp hb
    obtain ⟨hbj,hrest'⟩ := Finset.mem_erase.mp hrest
    obtain ⟨hbi,hb'⟩ := Finset.mem_erase.mp hrest'
    exact ⟨b,hb',hbi,hbj,hbk⟩
  have intersectEq (i j k b : α) (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (hb : b ∈ B)
      (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) (hbk : b ≠ k) :
      A b = T i ∩ T j ∩ T k ∧ r (A b) = 1 := by
    have H := three_planes_inter_rank F hc r mono T hB rankLower hT hi hj hk hb
      hij hki hkj hbi hbj hbk
    have hTF := hc (hc (hT i hi).1 (hT j hj).1) (hT k hk).1
    have hA := Ac b hb
    have hAT := hA.2.2 _ hTF H.2
    have hl : 1 ≤ r (A b) := by
      have hll := rankLower (Finset.singleton_subset_iff.mpr hb) hA.1 (Finset.singleton_subset_iff.mpr hA.2.1)
      simpa only [Finset.card_singleton] using hll
    have eq : A b = T i ∩ T j ∩ T k := by
      by_contra hne
      have ht := mono hA.1 hTF (Finset.ssubset_iff_subset_ne.mpr ⟨hAT,hne⟩)
      omega
    exact ⟨eq,eq ▸ H.1⟩
  refine ⟨A, ?_, ?_⟩
  · intro b hb
    have bb := Ac b hb
    have cc := Finset.card_erase_add_one hb
    obtain ⟨i,hi,j,hj,k,hk,hij,hki,hkj⟩ := finite_three_members
      (show 3 ≤ (B.erase b).card by omega)
    have ii := Finset.mem_erase.mp hi
    have jj := Finset.mem_erase.mp hj
    have kk := Finset.mem_erase.mp hk
    have eq := intersectEq i j k b ii.2 jj.2 kk.2 hb hij hki hkj
      (Ne.symm ii.1) (Ne.symm jj.1) (Ne.symm kk.1)
    exact ⟨bb.1,eq.2,bb.2.1⟩
  · intro x hx
    obtain ⟨i,hi,j,hj,k,hk,hij,hki,hkj⟩ := finite_three_members (hcov x hx)
    have ii := Finset.mem_filter.mp hi
    have jj := Finset.mem_filter.mp hj
    have kk := Finset.mem_filter.mp hk
    obtain ⟨b,hb,hbi,hbj,hbk⟩ := third_exists i j k ii.1 jj.1 kk.1 hij hki hkj
    have hh := intersectEq i j k b ii.1 jj.1 kk.1 hb hij hki hkj hbi hbj hbk
    exact ⟨b,hb,hh.1 ▸ Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨ii.2,jj.2⟩,kk.2⟩⟩

include hc mono in
theorem atom_cover_bounds_plane
    {U P B : Finset α} (A : α → Finset α)
    (h0 : ∅ ∈ F) (hU : ∀ D ∈ F, D ⊆ U)
    (hAtoms : ∀ b ∈ B, A b ∈ F ∧ r (A b) = 1)
    (hCov : ∀ x ∈ U \ P, ∃ b ∈ B, x ∈ A b) :
    (F.filter (P ⊆ ·)).card ≤ 2 ^ B.card := by
  classical
  let f (D : Finset α) := B.filter (fun b => A b ⊆ D)
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn f
  · intro D hD
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro D hD D' hD' eq
    have d := Finset.mem_filter.mp hD
    have d' := Finset.mem_filter.mp hD'
    have ff (X Y : Finset α) (hx : X ∈ F) (hy : P ⊆ Y) (hh : f X = f Y) : X ⊆ Y := by
      intro x h
      by_cases hp : x ∈ P
      · exact hy hp
      · obtain ⟨b,hB,hAb⟩ := hCov x (Finset.mem_sdiff.mpr ⟨hU X hx h,hp⟩)
        have ha := hAtoms b hB
        have hhx : A b ⊆ X := by
          rcases rank_one_trace F hc r mono h0 ha.1 ha.2 X hx with he | he
          · have hh : x ∈ X ∩ A b := Finset.mem_inter.mpr ⟨h,hAb⟩
            rw [he] at hh
            exact False.elim (Finset.notMem_empty x hh)
          · exact he ▸ Finset.inter_subset_left
        have hf : b ∈ f X := Finset.mem_filter.mpr ⟨hB,hhx⟩
        have hf' : b ∈ f Y := hh ▸ hf
        have sub : A b ⊆ Y := (Finset.mem_filter.mp hf').2
        exact sub hAb
    exact Finset.Subset.antisymm (ff D D' d.1 d'.2 eq) (ff D' D d'.1 d.2 eq.symm)


include hc in
theorem cover_product {U P W : Finset α} (hU : ∀ A ∈ F, A ⊆ U)
    (hcov : U ⊆ P ∪ W) :
    (F.filter (P ⊆ ·)).card * (F.filter (W ⊆ ·)).card ≤ F.card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun ab => ab.1 ∩ ab.2)
  · intro ab hab
    obtain ⟨a,b⟩ := ab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact hc (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
  · intro ab hab cd hcd eq
    obtain ⟨a,b⟩ := ab
    obtain ⟨c,d⟩ := cd
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc',hd⟩ := Finset.mem_product.mp hcd
    have recover (X Y A B : Finset α) (hXF : X ∈ F) (hXA : A ⊆ X)
        (hYB : B ⊆ Y) (hu' : U ⊆ A ∪ B) : X = A ∪ (X ∩ Y) := by
      apply Finset.Subset.antisymm ?_ (Finset.union_subset hXA Finset.inter_subset_left)
      intro x hx
      rcases Finset.mem_union.mp (hu' (hU X hXF hx)) with hh | hh
      · exact Finset.mem_union_left _ hh
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,hYB hh⟩)
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hc'' := Finset.mem_filter.mp hc'
    have hd' := Finset.mem_filter.mp hd
    apply Prod.ext
    · change a = c
      rw [recover a b P W ha'.1 ha'.2 hb'.2 hcov,recover c d P W hc''.1 hc''.2 hd'.2 hcov]
      exact congrArg (P ∪ ·) eq
    · change b = d
      have hcov' : U ⊆ W ∪ P := by simpa [Finset.union_comm] using hcov
      rw [recover b a W P hb'.1 hb'.2 ha'.2 hcov',recover d c W P hd'.1 hd'.2 hc''.2 hcov']
      have eq' : b ∩ a = d ∩ c := by simpa [Finset.inter_comm] using eq
      exact congrArg (W ∪ ·) eq'

def occurs (R : Finset (Finset α)) (s : Finset α) : ℕ :=
  (R.filter (s ⊆ ·)).card

abbrev pointOccurs (R : Finset (Finset α)) (x : α) : ℕ :=
  (R.filter (x ∈ ·)).card

theorem point_double_count (R : Finset (Finset α)) (B : Finset α) :
    (∑ x ∈ B, pointOccurs R x) = ∑ A ∈ R, (B ∩ A).card := by
  calc
    _ = ∑ x ∈ B, ∑ A ∈ R, (if x ∈ A then 1 else 0) := by simp only [Finset.card_filter]
    _ = ∑ A ∈ R, ∑ x ∈ B, (if x ∈ A then 1 else 0) := Finset.sum_comm
    _ = _ := by simp

theorem subset_marginal (R : Finset (Finset α)) (B : Finset α) :
    (∑ x ∈ B, pointOccurs R x) ≤ (B.card - 1) * R.card + occurs R B := by
  classical
  by_cases hB : B.Nonempty
  · rw [point_double_count]
    have hsum : (∑ _ ∈ R, (B.card - 1)) = (B.card - 1) * R.card := by simp [Nat.mul_comm]
    rw [← hsum, occurs,Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro A _
    by_cases h : B ⊆ A
    · rw [Finset.inter_eq_left.mpr h,if_pos h]
      have := Finset.card_pos.mpr hB
      omega
    · rw [if_neg h, Nat.add_zero]
      have hsub : B ∩ A ⊂ B := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left,fun he => h (he ▸ Finset.inter_subset_right)⟩
      have := Finset.card_lt_card hsub
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
    simp

theorem deficiency_bound (R : Finset (Finset α)) (B : Finset α)
    (hB : B.card = 4) :
    (R.filter (fun A => (B ∩ A).card ≠ 3)).card + (∑ x ∈ B, pointOccurs R x) ≤
      3 * R.card + 2 * occurs R B := by
  classical
  rw [point_double_count]
  have q : (∑ _ ∈ R, (3 : ℕ)) = 3 * R.card := by simp [Nat.mul_comm]
  rw [← q, occurs,Finset.card_filter,Finset.card_filter,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := B) (s₂ := A))
  by_cases h : B ⊆ A
  · rw [Finset.inter_eq_left.mpr h,hB]
    simp [h]
  · rw [if_neg h,mul_zero,add_zero]
    have hs : B ∩ A ⊂ B := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left,fun he => h (he ▸ Finset.inter_subset_right)⟩
    have hh := Finset.card_lt_card hs
    by_cases H : (B ∩ A).card = 3 <;> simp [H] <;> omega

def inBucket (B : Finset α) (i : α) (A : Finset α) :=
  B.erase i ⊆ A ∧ i ∉ A

instance (B : Finset α) (i : α) : DecidablePred (inBucket B i) :=
  fun A => inferInstanceAs (Decidable (_ ∧ _))

theorem exact_bucket_frequency (R : Finset (Finset α)) (B : Finset α)
    (hB : B.card = 4) (y : α) :
    pointOccurs R y ≤ (R.filter (fun A => (B ∩ A).card ≠ 3)).card +
      ∑ i ∈ B, (R.filter (fun A => inBucket B i A ∧ y ∈ A)).card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  by_cases hy : y ∈ A
  · rw [if_pos hy]
    by_cases h : (B ∩ A).card = 3
    · rw [if_neg (not_not.mpr h),zero_add]
      have hsub : B ∩ A ⊆ B := Finset.inter_subset_left
      have cnt := Finset.card_sdiff_add_card_eq_card hsub
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (B \ (B ∩ A)).card by omega)
      have hi' := Finset.mem_sdiff.mp hi
      have hna : i ∉ A := fun ha => hi'.2 (Finset.mem_inter.mpr ⟨hi'.1,ha⟩)
      have sub : B.erase i ⊆ A := by
        intro x hx
        obtain ⟨hne,hxB⟩ := Finset.mem_erase.mp hx
        by_contra hax
        have hx' : x ∈ B \ (B ∩ A) := Finset.mem_sdiff.mpr
          ⟨hxB,fun hh => hax (Finset.mem_inter.mp hh).2⟩
        have one : (B \ (B ∩ A)).card ≤ 1 := by omega
        exact hne ((Finset.card_le_one.mp one) x hx' i hi)
      have hbk : inBucket B i A := ⟨sub,hna⟩
      have one : 1 ≤ ∑ j ∈ B, (if inBucket B j A ∧ y ∈ A then 1 else 0) := by
        have h1 := Finset.single_le_sum (f := fun j => if inBucket B j A ∧ y ∈ A then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) hi'.1
        simpa [hbk,hy] using h1
      exact one
    · simp [h]
  · simp [hy]


include hc mono in
theorem rank_four_container_count
    (top : ∀ A ∈ F, r A ≤ 5)
    {U C : Finset α} (hU : ∀ A ∈ F, A ⊆ U)
    (hC : C ∈ F) (hr : 4 ≤ r C) (hn : C.Nonempty) :
    occurs F C ≤ U.card := by
  have bound := card_fiber_le_of_rank_four F (F.filter (C ⊆ ·)) hc r mono top
    hC hr (E := U \ C) (by
      intro A hA
      have ha := Finset.mem_filter.mp hA
      refine ⟨ha.1,ha.2,?_⟩
      intro x hx
      have h := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hU A ha.1 h.1,h.2⟩)
  unfold occurs
  have c := Finset.card_sdiff_add_card_eq_card (hU C hC)
  have pos := Finset.card_pos.mpr hn
  omega

include hc mono in
theorem high_seed_occurs_at_most_n
    (top : ∀ A ∈ F, r A ≤ 5)
    {U S : Finset α} (hU : ∀ A ∈ F, A ⊆ U) (hs : S.Nonempty)
    (hr : ∀ A ∈ F, S ⊆ A → 4 ≤ r A) :
    occurs F S ≤ U.card := by
  classical
  by_cases h : ∃ A ∈ F, S ⊆ A
  · obtain ⟨C,hC,hSC,hmin⟩ := least_of_closed F hc S h
    have hsub : F.filter (S ⊆ ·) ⊆ F.filter (C ⊆ ·) := by
      intro A hA
      have ha := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨ha.1,hmin A ha.1 ha.2⟩
    exact (Finset.card_le_card hsub).trans
      (rank_four_container_count F hc r mono top hU hC (hr C hC hSC) (hs.mono hSC))
  · have he : F.filter (S ⊆ ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro A hA
      exact h ⟨A,(Finset.mem_filter.mp hA).1,(Finset.mem_filter.mp hA).2⟩
    simp [occurs,he]

theorem small_occ_gt
    (R : Finset (Finset α)) (f p n : ℕ)
    (rSize : R.card + p = f) (hbig : f + 8*n < 4*p)
    (hex : f ≤ 2*(R.card+n))
    (S : Finset α) (hS : S.card ≤ 3)
    (freq : ∀ x ∈ S, f ≤ 2*(pointOccurs R x+n)) :
    n < occurs R S := by
  have sumFreq : S.card * f ≤
      2*((∑ x ∈ S, pointOccurs R x)+ S.card*n) := by
    have sf := Finset.sum_le_sum (s := S) freq
    simpa [Nat.mul_add, Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using sf
  have hsub := subset_marginal R S
  by_contra hn
  push Not at hn
  have sum_bound : (∑ x ∈ S, pointOccurs R x) ≤ (S.card-1)*R.card+n :=
    hsub.trans (Nat.add_le_add_left hn _)
  interval_cases d : S.card <;> norm_num at sumFreq sum_bound <;>
    try omega
  unfold occurs at hn
  have eq : S = ∅ := Finset.card_eq_zero.mp d
  have hR : (R.filter (S ⊆ ·)).card = R.card := by simp [eq]
  omega


theorem filter_partition (F : Finset (Finset α)) (p : Finset α → Prop) [DecidablePred p] :
    (F.filter p).card + (F.filter (fun A => ¬ p A)).card = F.card := by
  simp only [Finset.card_filter,← Finset.sum_add_distrib]
  have ee : (∑ _ ∈ F, (1 : ℕ)) = F.card := by simp
  rw [← ee]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : p A <;> simp [h]

include hc mono in
theorem plane_exterior_residual
    (top : ∀ A ∈ F, r A ≤ 5)
    {U P : Finset α} (hU : ∀ A ∈ F, A ⊆ U)
    (hP : P ∈ F) (hr : r P = 3)
    (freq : ∀ x ∈ U, F.card ≤ 2*pointOccurs F x) :
    ∀ y ∈ U \ P, F.card ≤ 2*(pointOccurs (F.filter (fun A => ¬ P ⊆ A)) y + U.card) := by
  intro y hy
  have bnd := high_seed_occurs_at_most_n F hc r mono top hU
    (S := insert y P) (by simp) (by
      intro A hA hh
      have sub : P ⊆ A := (Finset.subset_insert _ _).trans hh
      have lt := mono hP hA ((Finset.ssubset_iff_of_subset sub).mpr
        ⟨y,hh (Finset.mem_insert_self _ _),(Finset.mem_sdiff.mp hy).2⟩)
      omega)
  let fy := F.filter (y ∈ ·)
  have fp := filter_partition fy (P ⊆ ·)
  rw [Finset.filter_filter,Finset.filter_filter] at fp
  have p1 : (F.filter (fun A => y ∈ A ∧ P ⊆ A)).card = occurs F (insert y P) := by
    unfold occurs
    simp only [Finset.insert_subset_iff]
  have p2 : (F.filter (fun A => y ∈ A ∧ ¬ P ⊆ A)).card =
      ((F.filter (fun A => ¬ P ⊆ A)).filter (y ∈ ·)).card := by
    rw [Finset.filter_filter]
    simp [and_comm]
  rw [p1,p2] at fp
  change occurs F (insert y P) + pointOccurs (F.filter (fun A => ¬ P ⊆ A)) y = pointOccurs F y at fp
  have f := freq y (Finset.mem_sdiff.mp hy).1
  omega

theorem bucket_upper_from_missing (R : Finset (Finset α)) (B : Finset α)
    (i y : α) :
    (R.filter (fun A => inBucket B i A ∧ y ∈ A)).card + pointOccurs R i ≤ R.card := by
  have h := filter_partition R (i ∈ ·)
  change pointOccurs R i + (R.filter (fun A => i ∉ A)).card = R.card at h
  have h' : R.filter (fun A => inBucket B i A ∧ y ∈ A) ⊆ R.filter (fun A => i ∉ A) := by
    intro A hA
    obtain ⟨ra,bk,_⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨ra,bk.2⟩
  have := Finset.card_le_card h'
  omega

theorem bucket_count_consequence (R : Finset (Finset α)) (B : Finset α)
    (T : α → Finset α) (f p n d : ℕ)
    (hB : B.card = 4) (hR : R.card + p = f)
    (lower : ∀ x ∈ B, f ≤ 2*(pointOccurs R x+n)) (allfour : occurs R B ≤ n)
    (y : α) (freq : f ≤ 2*(pointOccurs R y+n))
    (out : ∀ i ∈ B, y ∉ T i → (R.filter (fun A => inBucket B i A ∧ y ∈ A)).card ≤ n)
    (hd0 : 1 ≤ d) (hd : d ≤ 2) (ht : (B.filter (fun b => y ∈ T b)).card ≤ d) :
    (6+2*d)*p ≤ (1+d)*f+22*n := by
  classical
  have z := deficiency_bound R B hB
  have ss := Finset.sum_le_sum (s := B) lower
  have sumLo : 4*f ≤ 2*((∑ x ∈ B, pointOccurs R x)+4*n) := by
    simpa [hB,Nat.mul_add,Finset.sum_add_distrib,Finset.mul_sum, Nat.mul_assoc,
      Nat.mul_comm,Nat.mul_left_comm] using ss
  have fyt := exact_bucket_frequency R B hB y
  let bucket (i : α) := (R.filter (fun A => inBucket B i A ∧ y ∈ A)).card
  change pointOccurs R y ≤ _ + ∑ i ∈ B, bucket i at fyt
  obtain ⟨J,hJ,hJB,hJc⟩ := Finset.exists_subsuperset_card_eq
     (Finset.filter_subset (fun b => y ∈ T b) B) ht (by omega)
  have jb : (∑ i ∈ J, (2 * bucket i + 2*p)) ≤ ∑ _ ∈ J, (f+2*n) := by
    apply Finset.sum_le_sum
    intro i hi
    have hm := bucket_upper_from_missing R B i y
    change bucket i + _ ≤ _ at hm
    have hl := lower i (hJB hi)
    omega
  have jbb : 2*(∑ i ∈ J, bucket i) + 2*d*p ≤ d*(f+2*n) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum, hJc, Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using jb
  have nb : (∑ i ∈ B \ J, bucket i) ≤ (4-d)*n := by
    have hs : (∑ i ∈ B \ J, bucket i) ≤ ∑ _ ∈ B \ J, n := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hbi,hji⟩ := Finset.mem_sdiff.mp hi
      exact out i hbi (fun hu => hji (hJ (Finset.mem_filter.mpr ⟨hbi,hu⟩)))
    have hc' := Finset.card_sdiff_add_card_eq_card hJB
    have hcc : (B \ J).card = 4-d := by omega
    simpa [hcc] using hs
  have se := Finset.sum_sdiff hJB (f := bucket)
  interval_cases d <;> norm_num at jbb nb ⊢ <;> omega


include hc mono in
theorem exterior_planes
    (top : ∀ A ∈ F, r A ≤ 5)
    {U P : Finset α} (hU : ∀ A ∈ F, A ⊆ U)
    (h0 : ∅ ∈ F) (hnU : U ∉ F)
    (hP : P ∈ F) (hr : r P = 3) (hPc : 3 ≤ P.card)
    (freq : ∀ x ∈ U, F.card ≤ 2*pointOccurs F x)
    (hlarge : F.card + 8*U.card < 4*occurs F P) :
    ∃ B ⊆ U \ P, B.card = 4 ∧
      ∃ T : α → Finset α,
        (∀ {S C}, S ⊆ B → C ∈ F → S ⊆ C → S.card ≤ r C) ∧
        (∀ i ∈ B, T i ∈ F ∧ r (T i) ≤ 3 ∧ B.erase i ⊆ T i ∧ i ∉ T i) ∧
        ∀ y ∈ U \ P, ∀ d, 1 ≤ d → d ≤ 2 →
          (B.filter (fun i => y ∈ T i)).card ≤ d →
          (6+2*d)*occurs F P ≤ (1+d)*F.card+22*U.card := by
  classical
  let E := U \ P
  let R := F.filter (fun A => ¬ P ⊆ A)
  let p := occurs F P
  let f := F.card
  let n := U.card
  have rSize : R.card + p = f := by
    simpa [p,R,f,occurs,Nat.add_comm] using filter_partition F (P ⊆ ·)
  have hh : f + 8*n < 4*p := hlarge
  have psub := hU P hP
  have pprop : P ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨psub,fun eq => hnU (eq ▸ hP)⟩
  obtain ⟨x,hxU,hxP⟩ := (Finset.ssubset_iff_of_subset psub).mp pprop
  have hn : 4 ≤ n := by
    have lt := Finset.card_lt_card pprop
    change 4 ≤ U.card
    omega
  have fR : ∀ y ∈ E, f ≤ 2*(pointOccurs R y+n) :=
    plane_exterior_residual F hc r mono top hU hP hr freq
  have fRlen : f ≤ 2*(R.card+n) := by
    have h := fR x (Finset.mem_sdiff.mpr ⟨hxU,hxP⟩)
    have h' : pointOccurs R x ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have smallOccurs : ∀ S ⊆ E, S.card ≤ 3 → n < occurs R S := by
    intro S hS hs
    exact small_occ_gt R f p n rSize hh fRlen S hs (fun y hy => fR y (hS hy))
  have subst (S : Finset α) : occurs R S ≤ occurs F S := by
    apply Finset.card_le_card
    intro A hA
    have ha := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha.1).1,ha.2⟩
  have small : ∀ S ⊆ E, S.card ≤ 3 → ∃ A ∈ F, S ⊆ A ∧ r A ≤ 3 := by
    intro S hS hs
    by_cases he : S.Nonempty
    · by_contra h
      have rankHigh : ∀ A ∈ F, S ⊆ A → 4 ≤ r A := by
        intro A hAF hAS
        by_contra hi
        exact h ⟨A,hAF,hAS,by omega⟩
      have upto := high_seed_occurs_at_most_n F hc r mono top hU he rankHigh
      have low := smallOccurs S hS hs
      exact (not_lt_of_ge ((subst S).trans upto)) low
    · have he' := Finset.not_nonempty_iff_eq_empty.mp he
      have h0P : r ∅ ≤ 3 := by
        have hp : (∅ : Finset α) ⊂ P := Finset.empty_ssubset.mpr (Finset.card_pos.mp (by omega))
        have hl := mono h0 hP hp
        omega
      exact ⟨∅,h0,by simp [he'],h0P⟩
  have nocover : ∀ A ∈ F, r A ≤ 3 → ¬ E ⊆ A := by
    intro A hA hAr hAE
    obtain ⟨S,hSE,hSc,hgen⟩ := greedy_generators F hc r mono h0 hA hAE
    have obs := smallOccurs S hSE (hSc.trans hAr)
    have occurs_ineq : occurs R S ≤ occurs F E := by
      apply Finset.card_le_card
      intro D hD
      have hd := Finset.mem_filter.mp hD
      have hDF := (Finset.mem_filter.mp hd.1).1
      exact Finset.mem_filter.mpr ⟨hDF,hgen D hDF hd.2⟩
    have cov : U ⊆ P ∪ E := by
      intro y hy
      by_cases h : y ∈ P
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy,h⟩)
    have cap := cover_product F hc hU cov
    change p * occurs F E ≤ f at cap
    have cg : 4 ≤ occurs F E := by omega
    have hm := Nat.mul_le_mul_left p cg
    omega
  obtain ⟨B,hBE,hBc,basisHigh⟩ := four_basis F hc r mono h0 small nocover
  have bound₀ : occurs R B ≤ n := (subst B).trans
    (high_seed_occurs_at_most_n F hc r mono top hU (Finset.card_pos.mp (by omega)) basisHigh)
  have rankLower {S A} (hSB : S ⊆ B) (hAF : A ∈ F) (hSA : S ⊆ A) : S.card ≤ r A :=
    proper_basis_subset_rank F hc r mono h0 hBE hBc basisHigh small hSB hAF hSA
  have plan : ∀ i ∈ B, ∃ A ∈ F, B.erase i ⊆ A ∧ r A ≤ 3 ∧
      ∀ D ∈ F, B.erase i ⊆ D → A ⊆ D := by
    intro i hi
    have card := Finset.card_erase_add_one hi
    obtain ⟨D,hD,hse,hrD⟩ := small (B.erase i) ((Finset.erase_subset _ _).trans hBE) (by omega)
    obtain ⟨A,hA,hASE,hmin⟩ := least_of_closed F hc _ ⟨D,hD,hse⟩
    have hrA : r A ≤ 3 := by
      rcases eq_or_ne A D with h | h
      · simpa [h] using hrD
      · exact (mono hA hD (Finset.ssubset_iff_subset_ne.mpr ⟨hmin D hD hse,h⟩)).le.trans hrD
    exact ⟨A,hA,hASE,hrA,hmin⟩
  let T (i : α) : Finset α := if h : i ∈ B then (plan i h).choose else ∅
  have propT i (hi : i ∈ B) :
      T i ∈ F ∧ B.erase i ⊆ T i ∧ r (T i) ≤ 3 ∧
        ∀ D ∈ F, B.erase i ⊆ D → T i ⊆ D := by
    simpa [T,hi] using (plan i hi).choose_spec
  have hT : ∀ i ∈ B, T i ∈ F ∧ r (T i) ≤ 3 ∧ B.erase i ⊆ T i ∧ i ∉ T i := by
    intro i hi
    have tp := propT i hi
    refine ⟨tp.1,tp.2.2.1,tp.2.1,?_⟩
    intro h
    have inc : B ⊆ T i := by
      intro z hz
      by_cases hh : z = i
      · exact hh ▸ h
      · exact tp.2.1 (Finset.mem_erase.mpr ⟨hh,hz⟩)
    have le := basisHigh (T i) tp.1 inc
    omega
  refine ⟨B,hBE,hBc,T,fun h₁ h₂ h₃ => rankLower h₁ h₂ h₃,hT,?_⟩
  intro y hy d hd0 hd hcnt
  apply bucket_count_consequence R B T f p n d hBc rSize (fun x hx => fR x (hBE hx))
    bound₀ y (fR y hy) ?_ hd0 hd hcnt
  intro i hi hny
  have tp := propT i hi
  have cr := Finset.card_erase_add_one hi
  have rl := rankLower (Finset.erase_subset i B) tp.1 tp.2.1
  have seed := high_seed_occurs_at_most_n F hc r mono top hU
    (S := insert y (T i)) (by simp) (by
      intro A hA hinc
      have hsub : T i ⊆ A := (Finset.subset_insert _ _).trans hinc
      have hlt := mono tp.1 hA ((Finset.ssubset_iff_of_subset hsub).mpr
        ⟨y,hinc (Finset.mem_insert_self y _),hny⟩)
      omega)
  apply (Finset.card_le_card ?_).trans seed
  intro A hA
  obtain ⟨ra,bk,hy'⟩ := Finset.mem_filter.mp hA
  have hA' := (Finset.mem_filter.mp ra).1
  exact Finset.mem_filter.mpr ⟨hA',Finset.insert_subset_iff.mpr
    ⟨hy',tp.2.2.2 A hA' bk.1⟩⟩

include hc mono in
theorem universal_rank_three_plane_cap
    (top : ∀ A ∈ F, r A ≤ 5)
    {U P : Finset α} (hU : ∀ A ∈ F, A ⊆ U)
    (h0 : ∅ ∈ F) (hnU : U ∉ F)
    (hP : P ∈ F) (hr : r P = 3) (hPc : 3 ≤ P.card)
    (freq : ∀ x ∈ U, F.card ≤ 2*pointOccurs F x) :
    10 * occurs F P ≤ 3 * F.card + 22 * U.card := by
  by_contra hbad
  push Not at hbad
  have hlarge : F.card + 8*U.card < 4*occurs F P := by omega
  obtain ⟨B,hBE,hBc,T,rl,hT,H⟩ := exterior_planes F hc r mono top hU h0 hnU hP hr hPc freq hlarge
  have cov : ∀ y ∈ U \ P, 3 ≤ (B.filter (fun i => y ∈ T i)).card := by
    intro y hy
    by_contra hn
    have bd := H y hy 2 (by decide) (by decide) (by omega)
    omega
  obtain ⟨A,hA,hCov⟩ := atom_cover_from_triples F hc r mono T hBc rl hT cov
  have p16 := atom_cover_bounds_plane F hc r mono A h0 hU
    (fun b hb => ⟨(hA b hb).1,(hA b hb).2.1⟩) hCov
  rw [hBc] at p16
  change occurs F P ≤ 16 at p16
  have hdis : Disjoint P B := by
    rw [Finset.disjoint_left]
    intro x hx hp
    exact (Finset.mem_sdiff.mp (hBE hp)).2 hx
  have hl := Finset.card_le_card (Finset.union_subset (hU P hP) (hBE.trans Finset.sdiff_subset))
  rw [Finset.card_union_of_disjoint hdis] at hl
  have hp : occurs F P ≤ F.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega


include hc mono in
theorem universal_rank_three_plane_cap_real
    (top : ∀ A ∈ F, r A ≤ 5)
    {U P : Finset α} (hU : ∀ A ∈ F, A ⊆ U)
    (h0 : ∅ ∈ F) (hnU : U ∉ F)
    (hP : P ∈ F) (hr : r P = 3) (hPc : 3 ≤ P.card)
    (freq : ∀ x ∈ U, F.card ≤ 2*pointOccurs F x) :
    (occurs F P : ℝ) ≤ (3/5) * ((F.card : ℝ)/2) + (11/5)*U.card := by
  have h := universal_rank_three_plane_cap F hc r mono top hU h0 hnU hP hr hPc freq
  have hreal : (10:ℝ) * occurs F P ≤ 3 * F.card + 22 * U.card := by exact_mod_cast h
  linarith


include hc mono in
theorem six_rank_two_exterior_cover
    (top : ∀ A ∈ F, r A ≤ 5)
    {U P : Finset α} (hU : ∀ A ∈ F, A ⊆ U)
    (h0 : ∅ ∈ F) (hnU : U ∉ F)
    (hP : P ∈ F) (hr : r P = 3) (hPc : 3 ≤ P.card)
    (freq : ∀ x ∈ U, F.card ≤ 2*pointOccurs F x)
    (high : F.card + 11 * U.card < 4 * occurs F P) :
    ∃ planes : Finset (Finset α), planes.card ≤ 6 ∧
      (∀ W ∈ planes, W ∈ F ∧ r W = 2) ∧
      ∀ y ∈ U \ P, ∃ W ∈ planes, y ∈ W := by
  classical
  have hlarge : F.card + 8*U.card < 4*occurs F P := by omega
  obtain ⟨B,hBE,hBc,T,rl,hT,H⟩ := exterior_planes F hc r mono top hU h0 hnU hP hr hPc freq hlarge
  have cov : ∀ y ∈ U \ P, 1 < (B.filter (fun i => y ∈ T i)).card := by
    intro y hy
    by_contra hn
    have bd := H y hy 1 (by decide) (by decide) (by omega)
    omega
  let W (S : Finset α) := U.filter (fun y => ∀ i ∈ S, y ∈ T i)
  let Z := (B.powersetCard 2).image W
  have cardZ : Z.card ≤ 6 := by
    have h := Finset.card_image_le (s := B.powersetCard 2) (f := W)
    rw [Finset.card_powersetCard,hBc] at h
    exact h
  have wPair (i j : α) (hi : i ∈ B) :
      W {i,j} = T i ∩ T j := by
    ext y
    constructor
    · intro hy
      have h := (Finset.mem_filter.mp hy).2
      exact Finset.mem_inter.mpr ⟨h i (by simp),h j (by simp)⟩
    · intro hy
      have hh := Finset.mem_inter.mp hy
      apply Finset.mem_filter.mpr
      refine ⟨hU (T i) (hT i hi).1 hh.1,?_⟩
      intro b hb
      simp only [Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hh.1
      · exact hh.2
  refine ⟨Z,cardZ,?_,?_⟩
  · intro A hA
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hSsub,hSc⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨i,j,hne,rfl⟩ := Finset.card_eq_two.mp hSc
    have hi := hSsub (show i ∈ ({i,j} : Finset α) by simp)
    have hj := hSsub (show j ∈ ({i,j} : Finset α) by simp)
    rw [wPair i j hi]
    exact ⟨hc (hT i hi).1 (hT j hj).1,two_planes_inter_rank F hc r mono T hBc rl hT hi hj hne⟩
  · intro y hy
    obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp (cov y hy)
    obtain ⟨hiB,hiT⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjB,hjT⟩ := Finset.mem_filter.mp hj
    refine ⟨W {i,j},Finset.mem_image.mpr ⟨{i,j},?_,rfl⟩,?_⟩
    · exact Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hiB,Finset.singleton_subset_iff.mpr hjB⟩,
          Finset.card_eq_two.mpr ⟨i,j,hne,rfl⟩⟩
    · rw [wPair i j hiB]
      exact Finset.mem_inter.mpr ⟨hiT,hjT⟩

#print axioms greedy_generators
#print axioms four_basis
#print axioms proper_basis_subset_rank
#print axioms two_planes_inter_rank
#print axioms three_planes_inter_rank
#print axioms rank_one_trace
#print axioms atom_cover_from_triples
#print axioms atom_cover_bounds_plane
#print axioms cover_product
#print axioms subset_marginal
#print axioms deficiency_bound
#print axioms exact_bucket_frequency
#print axioms high_seed_occurs_at_most_n
#print axioms small_occ_gt
#print axioms plane_exterior_residual
#print axioms bucket_count_consequence
#print axioms exterior_planes
#print axioms universal_rank_three_plane_cap
#print axioms universal_rank_three_plane_cap_real
#print axioms six_rank_two_exterior_cover
end FranklUniversalPlane
