import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathProofs.FranklHeightSixRestrictions.Normalized

/-!
# Minimal-counterexample deletion dichotomy, point-closure witnesses, and upper-fiber excess

Ports `frankl-height-six-finite-reduction-point-witness.lean` and
`frankl-height-six-upper-fiber-excess.lean` to the repository Lean 4.35 / Mathlib pin.
-/

namespace FranklHeightSixRestrictions

open Finset

section PointWitness
variable {α : Type*} [DecidableEq α]

structure PointSystem (F : Finset (Finset α)) (U : Finset α) where
  cl : α → Finset α
  closed : ∀ x ∈ U, cl x ∈ F
  self : ∀ x ∈ U, x ∈ cl x
  least : ∀ x ∈ U, ∀ A ∈ F, x ∈ A → cl x ⊆ A
  small : ∀ x ∈ U, (cl x).card ≤ 2
  injective : Set.InjOn cl U

def pCount (U : Finset α) (cl : α → Finset α) (x : α) : ℕ :=
  (U.filter (fun y => x ∈ cl y)).card


private abbrev freq (F : Finset (Finset α)) (x : α) := pointOccurs F x

theorem dominated_point_transfer {F : Finset (Finset α)} {U : Finset α}
    (sys : PointSystem F U) {y : α} (hy : y ∈ U) :
    ∃ z ∈ U, y ∈ sys.cl z ∧ pCount U sys.cl z = 1 := by
  let m := U.filter (fun z => y ∈ sys.cl z)
  have hym : y ∈ m := Finset.mem_filter.mpr ⟨hy, sys.self y hy⟩
  by_cases h : ∀ z ∈ m, z = y
  · refine ⟨y,hy,sys.self y hy,?_⟩
    unfold pCount
    change m.card = 1
    have C : m = {y} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => h x hx,fun eq => eq ▸ hym⟩
    simp [C]
  · push Not at h
    obtain ⟨z,hzm,hne⟩ := h
    have hz := Finset.mem_filter.mp hzm
    refine ⟨z,hz.1,hz.2,?_⟩
    have pair : ({z,y} : Finset α) ⊆ sys.cl z :=
      Finset.insert_subset_iff.mpr ⟨sys.self z hz.1,Finset.singleton_subset_iff.mpr hz.2⟩
    have two : (sys.cl z).card = 2 := by
      have cu := sys.small z hz.1
      have lb := Finset.card_le_card pair
      rw [Finset.card_pair hne] at lb
      omega
    have eqq : U.filter (fun w => z ∈ sys.cl w) = {z} := by
      ext w
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · intro hw
        have sub := sys.least z hz.1 (sys.cl w) (sys.closed w hw.1) hw.2
        have c := sys.small w hw.1
        have eq := Finset.eq_of_subset_of_card_le sub (by omega)
        exact sys.injective hw.1 hz.1 eq.symm
      · intro eq
        subst w
        exact ⟨hz.1,sys.self z hz.1⟩
    simp [pCount,eqq]

theorem dominated_outside_witness {F : Finset (Finset α)} {U A : Finset α}
    (sys : PointSystem F U) (hA : A ∈ F) {y : α} (hy : y ∈ U) (hny : y ∉ A) :
    ∃ z ∈ U, z ∉ A ∧ pCount U sys.cl z = 1 ∧
      (∀ B ∈ F, z ∈ B → y ∈ B) ∧ occurs F (insert z A) ≤ occurs F (insert y A) := by
  obtain ⟨z,hz,hzy,pc⟩ := dominated_point_transfer sys hy
  have hfor : ∀ B ∈ F, z ∈ B → y ∈ B :=
    fun B hB hb => sys.least z hz B hB hb hzy
  refine ⟨z,hz,fun ha => hny (hfor A hA ha),pc,hfor,?_⟩
  unfold occurs
  apply Finset.card_le_card
  intro B hB
  obtain ⟨hf,hs⟩ := Finset.mem_filter.mp hB
  obtain ⟨hzB,hAB⟩ := Finset.insert_subset_iff.mp hs
  exact Finset.mem_filter.mpr ⟨hf,Finset.insert_subset_iff.mpr ⟨hfor B hf hzB,hAB⟩⟩

theorem avoiding_from_point_closures {F : Finset (Finset α)} {U : Finset α}
    (sys : PointSystem F U) (h0 : ∅ ∈ F) (x y : α) :
    U.card + 1 ≤ pCount U sys.cl x + pCount U sys.cl y +
      (F.filter (fun A => x ∉ A ∧ y ∉ A)).card := by
  classical
  let S := U.filter (fun z => x ∉ sys.cl z ∧ y ∉ sys.cl z)
  let Q := F.filter (fun A => x ∉ A ∧ y ∉ A)
  have hcard : U.card ≤ pCount U sys.cl x + pCount U sys.cl y + S.card := by
    have co : (∑ _ ∈ U, (1:ℕ)) = U.card := by simp
    rw [← co]
    unfold pCount
    change _ ≤ _ + _ + (U.filter _).card
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    by_cases hx : x ∈ sys.cl a <;> by_cases hy : y ∈ sys.cl a <;> simp [hx,hy]
  let C := S.image sys.cl
  have hC : C.card = S.card := Finset.card_image_of_injOn
    (fun a ha b hb h => sys.injective (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h)
  have hnot : ∅ ∉ C := by
    intro he
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp he
    exact Finset.notMem_empty z (eq ▸ sys.self z (Finset.mem_filter.mp hz).1)
  have hsub : insert ∅ C ⊆ Q := by
    intro A ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_filter.mpr ⟨h0,by simp⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hu,hh⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨sys.closed z hu,hh⟩
  have hb := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot,hC] at hb
  change U.card + 1 ≤ pCount U sys.cl x + pCount U sys.cl y + Q.card
  omega

theorem pair_marginal_balance (F : Finset (Finset α)) (x y : α) :
    freq F x + freq F y + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card =
      F.card + (F.filter (fun A => x ∈ A ∧ y ∈ A)).card := by
  classical
  have co : (∑ _ ∈ F, (1:ℕ)) = F.card := by simp
  rw [← co]
  simp only [freq, pointOccurs, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx,hy]

theorem exact_pair_lower {F : Finset (Finset α)} {U : Finset α}
    (sys : PointSystem F U) (h0 : ∅ ∈ F) {x y : α}
    (hx : F.card ≤ 2 * freq F x) (hy : F.card ≤ 2 * freq F y) :
    U.card + 1 ≤ pCount U sys.cl x + pCount U sys.cl y +
      (F.filter (fun A => x ∈ A ∧ y ∈ A)).card := by
  have ha := avoiding_from_point_closures sys h0 x y
  have hb := pair_marginal_balance F x y
  omega


theorem singleton_line_point_incidence {F : Finset (Finset α)} {U H : Finset α}
    (sys : PointSystem F U) (single : ∀ x ∈ H, {x} ∈ F) :
    (∑ x ∈ H, pCount U sys.cl x) ≤ U.card := by
  classical
  have per : ∀ z ∈ U, (H ∩ sys.cl z).card ≤ 1 := by
    intro z hz
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    obtain ⟨hxH,hxC⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyH,hyC⟩ := Finset.mem_inter.mp hy
    have pair : ({x,y} : Finset α) ⊆ sys.cl z :=
      Finset.insert_subset_iff.mpr ⟨hxC,Finset.singleton_subset_iff.mpr hyC⟩
    have hh : ({x,y} : Finset α) = sys.cl z :=
      Finset.eq_of_subset_of_card_le pair (by rw [Finset.card_pair hne]; exact sys.small z hz)
    have hzxy : z ∈ ({x,y} : Finset α) := hh ▸ sys.self z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hzxy
    rcases hzxy with he | he
    · subst z
      have lean := sys.least x hz {x} (single x hxH) (Finset.mem_singleton_self x)
      exact hne ((Finset.mem_singleton.mp (lean hyC)).symm)
    · subst z
      have lean := sys.least y hz {y} (single y hyH) (Finset.mem_singleton_self y)
      exact hne (Finset.mem_singleton.mp (lean hxC))
  have hchange : (∑ x ∈ H, pCount U sys.cl x) = ∑ z ∈ U, (H ∩ sys.cl z).card := by
    calc
      _ = ∑ x ∈ H, ∑ z ∈ U, (if x ∈ sys.cl z then 1 else 0) := by simp only [pCount,Finset.card_filter]
      _ = ∑ z ∈ U, ∑ x ∈ H, (if x ∈ sys.cl z then 1 else 0) := Finset.sum_comm
      _ = _ := by simp
  rw [hchange]
  simpa using Finset.sum_le_sum per

theorem line_seed_lower_from_witness {F : Finset (Finset α)} {U H : Finset α}
    (sys : PointSystem F U) (h0 : ∅ ∈ F) (hH : H ∈ F) (hHU : H ⊆ U)
    (pointFreq : ∀ x ∈ U, F.card ≤ 2 * freq F x)
    (single : ∀ x ∈ H, {x} ∈ F)
    (properLineTrace : ∀ A ∈ F, ¬ H ⊆ A → (H ∩ A).card ≤ 1)
    {y : α} (hy : y ∈ U) (hny : y ∉ H) :
    H.card * U.card ≤ U.card + H.card * occurs F (insert y H) +
      (F.filter (fun A => ¬ H ⊆ A)).card := by
  classical
  obtain ⟨z,hz,hnz,hpz,_,hmono⟩ := dominated_outside_witness sys hH hy hny
  have lb x (hx : x ∈ H) : U.card ≤ pCount U sys.cl x + (F.filter (fun A => x ∈ A ∧ z ∈ A)).card := by
    have hl := exact_pair_lower sys h0 (pointFreq x (hHU hx)) (pointFreq z hz)
    omega
  have sumlb : H.card * U.card ≤
      (∑ x ∈ H, pCount U sys.cl x) + ∑ x ∈ H, (F.filter (fun A => x ∈ A ∧ z ∈ A)).card := by
    simpa [Finset.sum_add_distrib] using (Finset.sum_le_sum (s := H) lb)
  have hs := singleton_line_point_incidence sys single
  have heq : (∑ x ∈ H, (F.filter (fun A => x ∈ A ∧ z ∈ A)).card) =
      ∑ A ∈ F, (if z ∈ A then (H ∩ A).card else 0) := by
    calc
      _ = ∑ x ∈ H, ∑ A ∈ F, (if x ∈ A ∧ z ∈ A then 1 else 0) := by simp only [Finset.card_filter]
      _ = ∑ A ∈ F, ∑ x ∈ H, (if x ∈ A ∧ z ∈ A then 1 else 0) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro A _
        by_cases h : z ∈ A <;> simp [h]
  have hup : (∑ A ∈ F, (if z ∈ A then (H ∩ A).card else 0)) ≤
      H.card*occurs F (insert z H) + (F.filter (fun A => ¬ H ⊆ A)).card := by
    calc
      _ ≤ ∑ A ∈ F, ((if insert z H ⊆ A then H.card else 0) +
                     (if ¬ H ⊆ A then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro A hA
        by_cases h : H ⊆ A <;> by_cases hzA : z ∈ A
        · simp [Finset.insert_subset_iff,h,hzA,Finset.inter_eq_left.mpr h]
        · simp [Finset.insert_subset_iff,h,hzA]
        · simpa [Finset.insert_subset_iff,h,hzA] using properLineTrace A hA h
        · simp [Finset.insert_subset_iff,h,hzA]
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.card_filter,
          Finset.sum_const,nsmul_eq_mul,Nat.mul_comm]
        rfl
  rw [heq] at sumlb
  have hm := Nat.mul_le_mul_left H.card hmono
  omega


theorem rank_two_proper_trace {F : Finset (Finset α)} {H A : Finset α}
    (r : Finset α → ℕ)
    (mono : ∀ ⦃B C⦄, B ∈ F → C ∈ F → B ⊂ C → r B < r C)
    (h0 : ∅ ∈ F) (hH : H ∈ F) (hHr : r H = 2) (hI : H ∩ A ∈ F)
    (single : ∀ x ∈ H, {x} ∈ F) (hn : ¬ H ⊆ A) :
    (H ∩ A).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  have h0x := mono h0 (single x (Finset.mem_inter.mp hx).1)
    (show (∅ : Finset α) ⊂ {x} by simp)
  have hxI := mono (single x (Finset.mem_inter.mp hx).1) hI
    ((Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr hx)).mpr
      ⟨y,hy,by simpa using Ne.symm hne⟩)
  have hIH := mono hI hH (Finset.ssubset_iff_subset_ne.mpr
     ⟨Finset.inter_subset_left,fun eq => hn (eq ▸ Finset.inter_subset_right)⟩)
  omega

theorem rank_two_seed_lower {F : Finset (Finset α)} {U H : Finset α}
    (sys : PointSystem F U) (h0 : ∅ ∈ F) (hH : H ∈ F) (hHU : H ⊆ U)
    (pointFreq : ∀ x ∈ U, F.card ≤ 2 * freq F x) (single : ∀ x ∈ H, {x} ∈ F)
    (r : Finset α → ℕ)
    (mono : ∀ ⦃B C⦄, B ∈ F → C ∈ F → B ⊂ C → r B < r C)
    (hHr : r H = 2) (closed : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ∩ B ∈ F)
    {y : α} (hy : y ∈ U) (hny : y ∉ H) :
    H.card * U.card ≤ U.card + H.card * occurs F (insert y H) +
      (F.filter (fun A => ¬ H ⊆ A)).card :=
  line_seed_lower_from_witness sys h0 hH hHU pointFreq single
    (fun _ hA hn => rank_two_proper_trace r mono h0 hH hHr (closed hH hA) single hn) hy hny


theorem closure_minus_self_closed {F : Finset (Finset α)} {U C : Finset α} {x : α}
    (hC : C ∈ F) (_hxC : x ∈ C) (hCU : C ⊆ U)
    (closed : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ∩ B ∈ F)
    (least : ∀ B ∈ F, x ∈ B → C ⊆ B)
    (alternative : U.erase x ∈ F ∨
      ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A.erase x = B.erase x) :
    C.erase x ∈ F := by
  rcases alternative with hco | ⟨A,hA,B,hB,hne,hEq⟩
  · have eq : C.erase x = C ∩ U.erase x := by
      ext z
      simp only [Finset.mem_erase,Finset.mem_inter]
      exact ⟨fun h => ⟨h.2,h.1,hCU h.2⟩,fun h => ⟨h.2.1,h.1⟩⟩
    rw [eq]
    exact closed hC hco
  · have orient (D E : Finset α) (hd : D ∈ F) (he : E ∈ F)
        (hxD : x ∉ D) (hxE : x ∈ E) (hDE : D.erase x = E.erase x) : C.erase x ∈ F := by
      have hCE := least E he hxE
      have eq : C.erase x = C ∩ D := by
        ext z
        simp only [Finset.mem_erase,Finset.mem_inter]
        constructor
        · intro h
          have zE : z ∈ E.erase x := Finset.mem_erase.mpr ⟨h.1,hCE h.2⟩
          have zD : z ∈ D.erase x := hDE ▸ zE
          exact ⟨h.2,(Finset.mem_erase.mp zD).2⟩
        · intro h
          exact ⟨fun eq => hxD (eq ▸ h.2),h.1⟩
      rw [eq]
      exact closed hC hd
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · exfalso
      apply hne
      have ca := Finset.insert_erase hxA
      have cb := Finset.insert_erase hxB
      rw [← ca,← cb,hEq]
    · exact orient B A hB hA hxB hxA hEq.symm
    · exact orient A B hA hB hxA hxB hEq
    · exfalso
      apply hne
      simpa [Finset.erase_eq_of_notMem hxA,Finset.erase_eq_of_notMem hxB] using hEq

theorem closure_size_of_deletion_dichotomy
    {F : Finset (Finset α)} {U C : Finset α} {x : α}
    (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (rank_one : ∀ A ∈ F, r A = 1 → A.card ≤ 1)
    (h0 : ∅ ∈ F) (hC : C ∈ F) (hxC : x ∈ C) (hCU : C ⊆ U) (hCr : r C ≤ 2)
    (closed : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ∩ B ∈ F)
    (least : ∀ B ∈ F, x ∈ B → C ⊆ B)
    (alternative : U.erase x ∈ F ∨
      ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A.erase x = B.erase x) :
    C.card ≤ 2 := by
  have hEr := closure_minus_self_closed hC hxC hCU closed least alternative
  have cardEr := Finset.card_erase_add_one hxC
  by_contra hn
  have hne : (C.erase x).Nonempty := Finset.card_pos.mp (by omega)
  have lt0 := mono h0 hEr (Finset.empty_ssubset.mpr hne)
  have ltc := mono hEr hC ((Finset.ssubset_iff_of_subset (Finset.erase_subset x C)).mpr
    ⟨x,hxC,fun h => (Finset.mem_erase.mp h).1 rfl⟩)
  have rk : r (C.erase x) = 1 := by omega
  have small := rank_one _ hEr rk
  omega



theorem erase_inter (A B : Finset α) (x : α) :
    (A ∩ B).erase x = A.erase x ∩ B.erase x := by
  ext z
  simp [and_left_comm, and_comm]

theorem injective_projection_normalized
    {F : Finset (Finset α)} {U : Finset α} {r : Finset α → ℕ}
    (h : Normalized F U r) {x : α} (hx : x ∈ U)
    (nocotop : U.erase x ∉ F)
    (inj : Set.InjOn (fun A : Finset α => A.erase x) F) :
    ∃ r', Normalized (F.image (fun A => A.erase x)) (U.erase x) r' ∧
      (F.image (fun A => A.erase x)).card = F.card := by
  classical
  let K := F.image (fun A => A.erase x)
  have pre : ∀ A ∈ K, ∃ B ∈ F, B.erase x = A := fun A hA => Finset.mem_image.mp hA
  let r' (A : Finset α) : ℕ := if hA : A ∈ K then r ((pre A hA).choose) else 0
  have hr' (A : Finset α) (hA : A ∈ F) : r' (A.erase x) = r A := by
    have hAK : A.erase x ∈ K := Finset.mem_image.mpr ⟨A,hA,rfl⟩
    have hh := (pre _ hAK).choose_spec
    rw [show r' (A.erase x) = r ((pre _ hAK).choose) by simp [r',hAK]]
    exact congrArg r (inj hh.1 hA hh.2)
  have hcard : K.card = F.card := Finset.card_image_of_injOn inj
  refine ⟨r',?_,hcard⟩
  constructor
  · intro A B hA hB
    obtain ⟨C,hC,rfl⟩ := pre A hA
    obtain ⟨D,hD,rfl⟩ := pre B hB
    exact Finset.mem_image.mpr ⟨C ∩ D,h.closed hC hD,erase_inter C D x⟩
  · intro A B hA hB hs
    obtain ⟨C,hC,rfl⟩ := pre A hA
    obtain ⟨D,hD,rfl⟩ := pre B hB
    rw [hr' C hC,hr' D hD]
    have hh : (C ∩ D).erase x = C.erase x := by
      rw [erase_inter]
      exact Finset.inter_eq_left.mpr (Finset.ssubset_iff_subset_ne.mp hs).1
    have eq : C ∩ D = C := inj (h.closed hC hD) hC hh
    have sub : C ⊆ D := eq ▸ Finset.inter_subset_right
    apply h.mono hC hD
    exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => (Finset.ssubset_iff_subset_ne.mp hs).2 (congrArg (fun A => A.erase x) e)⟩
  · intro A hA
    obtain ⟨C,hC,rfl⟩ := pre A hA
    exact hr' C hC ▸ h.top C hC
  · intro A hA z hzA
    obtain ⟨C,hC,rfl⟩ := pre A hA
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzA).1,h.subset C hC (Finset.mem_erase.mp hzA).2⟩
  · exact Finset.mem_image.mpr ⟨∅,h.zero,by simp⟩
  · intro hU
    obtain ⟨A,hA,he⟩ := pre _ hU
    by_cases hh : x ∈ A
    · have e : A = U := by
        have h1 := Finset.insert_erase hh
        have h2 := Finset.insert_erase hx
        rw [← h1,← h2,he]
      exact h.noTop (e ▸ hA)
    · exact nocotop ((by simpa [Finset.erase_eq_of_notMem hh] using he : A = U.erase x) ▸ hA)
  · intro y hy
    have hyx := (Finset.mem_erase.mp hy).1
    have hEq : K.filter (y ∈ ·) = (F.filter (y ∈ ·)).image (fun A => A.erase x) := by
      ext A
      constructor
      · intro hA
        obtain ⟨hAK,hyA⟩ := Finset.mem_filter.mp hA
        obtain ⟨B,hB,hBA⟩ := pre A hAK
        have hyB : y ∈ B.erase x := hBA ▸ hyA
        exact Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,(Finset.mem_erase.mp hyB).2⟩,hBA⟩
      · intro hA
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hBF,hyB⟩ := Finset.mem_filter.mp hB
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨B,hBF,rfl⟩,Finset.mem_erase.mpr ⟨hyx,hyB⟩⟩
    have inj' : Set.InjOn (fun A : Finset α => A.erase x) ↑(F.filter (y ∈ ·)) :=
      fun _ ha _ hb e => inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 e
    change K.card ≤ 2 * (K.filter (y ∈ ·)).card
    rw [hcard,hEq,Finset.card_image_of_injOn inj']
    exact h.half y (Finset.mem_erase.mp hy).2

theorem minimal_deletion_dichotomy
    {F : Finset (Finset α)} {U : Finset α} {r : Finset α → ℕ}
    (h : Normalized F U r)
    (minimal : ∀ (F' : Finset (Finset α)) (U' : Finset α) (r' : Finset α → ℕ), Normalized F' U' r' → F'.card = F.card → U.card ≤ U'.card)
    {x : α} (hx : x ∈ U) :
    U.erase x ∈ F ∨ ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ A.erase x = B.erase x := by
  classical
  by_cases hc : U.erase x ∈ F
  · exact Or.inl hc
  right
  by_contra hn
  have inj : Set.InjOn (fun A : Finset α => A.erase x) F := by
    intro A hA B hB he
    by_contra hne
    exact hn ⟨A,hA,B,hB,hne,he⟩
  obtain ⟨r',hr',hsize⟩ := injective_projection_normalized h hx hc inj
  have contra := minimal _ _ _ hr' hsize
  have cardErase := Finset.card_erase_add_one hx
  omega


def pointSystem_of_minimal
    {F : Finset (Finset α)} {U : Finset α} {r : Finset α → ℕ}
    (h : Normalized F U r)
    (minimal : ∀ (F' : Finset (Finset α)) (U' : Finset α) (r' : Finset α → ℕ),
      Normalized F' U' r' → F'.card = F.card → U.card ≤ U'.card)
    (rank_one : ∀ A ∈ F, r A = 1 → A.card ≤ 1)
    (cl : α → Finset α)
    (isClosed : ∀ x ∈ U, cl x ∈ F)
    (self : ∀ x ∈ U, x ∈ cl x)
    (least : ∀ x ∈ U, ∀ A ∈ F, x ∈ A → cl x ⊆ A)
    (clRank : ∀ x ∈ U, r (cl x) ≤ 2)
    (distinct : Set.InjOn cl U) : PointSystem F U where
  cl := cl
  closed := isClosed
  self := self
  least := least
  small := fun x hx => closure_size_of_deletion_dichotomy r h.mono rank_one h.zero
    (isClosed x hx) (self x hx) (h.subset _ (isClosed x hx)) (clRank x hx) h.closed
    (least x hx) (minimal_deletion_dichotomy h minimal hx)
  injective := distinct


/-! ## Two-layer upper-fiber excess budget -/

/-- In an intersection-closed principal upper fiber of height at most two,
different proper supersets of the bottom have disjoint excess sets. -/
theorem disjoint_excess_of_two_layers {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (H A B : Finset α)
    (ha : A ∈ G) (hb : B ∈ G) (hne : A ≠ B)
    (hha : H ⊂ A) (hhb : H ⊂ B)
    (hclosed : ∀ X ∈ G, ∀ Y ∈ G, X ∩ Y ∈ G)
    (hheight : ∀ X ∈ G, ∀ Y ∈ G, H ⊂ X → ¬ X ⊂ Y) :
    Disjoint (A \ H) (B \ H) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have hxA := (Finset.mem_sdiff.mp hx).1
  have hxH := (Finset.mem_sdiff.mp hx).2
  have hxB := (Finset.mem_sdiff.mp hy).1
  have hI : A ∩ B ∈ G := hclosed A ha B hb
  have hHI : H ⊂ A ∩ B := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro y hyH
      exact Finset.mem_inter.mpr ⟨hha.le hyH, hhb.le hyH⟩
    · intro e
      apply hxH
      rw [e]
      exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
  by_cases hEq : A ∩ B = A
  · apply hheight (A ∩ B) hI B hb hHI
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
    intro e
    exact hne (hEq.symm.trans e)
  · exact hheight (A ∩ B) hI A ha hHI
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hEq⟩)

open scoped BigOperators

/-- Exact excess budget, for any specified subcollection of proper containers. -/
theorem card_mul_le_residual_of_two_layers {α : Type*} [DecidableEq α]
    (G C : Finset (Finset α)) (U H : Finset α) (r : ℕ)
    (hCG : C ⊆ G) (hHU : H ⊆ U)
    (hprops : ∀ A ∈ C, H ⊂ A ∧ A ⊆ U ∧ r ≤ (A \ H).card)
    (hclosed : ∀ X ∈ G, ∀ Y ∈ G, X ∩ Y ∈ G)
    (hheight : ∀ X ∈ G, ∀ Y ∈ G, H ⊂ X → ¬ X ⊂ Y) :
    C.card * r ≤ U.card - H.card := by
  let E : Finset α → Finset α := fun A => A \ H
  have hDis : (↑C : Set (Finset α)).PairwiseDisjoint E := by
    intro A ha B hb hab
    exact disjoint_excess_of_two_layers G H A B (hCG ha) (hCG hb) hab
      (hprops A ha).1 (hprops B hb).1 hclosed hheight
  have hSub : C.biUnion E ⊆ U \ H := by
    apply Finset.biUnion_subset.mpr
    intro A ha
    exact Finset.sdiff_subset_sdiff (hprops A ha).2.1 (fun _ he => he)
  calc
    C.card * r = ∑ A ∈ C, r := by simp
    _ ≤ ∑ A ∈ C, (E A).card := Finset.sum_le_sum (fun A ha => (hprops A ha).2.2)
    _ = (C.biUnion E).card := (Finset.card_biUnion hDis).symm
    _ ≤ (U \ H).card := Finset.card_mono hSub
    _ = U.card - H.card := Finset.card_sdiff_of_subset hHU


end PointWitness

end FranklHeightSixRestrictions
