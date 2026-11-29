import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ForcedExternal
section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

def neighbors (x : V) : Finset V := Finset.univ.filter (adj x)
def common (x y : V) : Finset V := Finset.univ.filter (fun z => adj x z ∧ adj y z)
def isClique (C : Finset V) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y

private theorem card_filter_split (C : Finset V) (p : V → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (C.filter p).card + ((Finset.univ \ C).filter p).card := by
  have e : Finset.univ.filter p = C.filter p ∪ (Finset.univ \ C).filter p := by
    ext j
    by_cases h : j ∈ C <;> simp [h]
  rw [e, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro a h1 h2
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
  exact h2.1 h1.1

private theorem count_indicator (C : Finset V) (p : V → Prop) [DecidablePred p] :
    (∑ x ∈ C, if p x then (1 : ℤ) else 0) = ((C.filter p).card : ℤ) := by
  rw [← Finset.sum_filter]
  simp

private theorem count_double (C : Finset V) (p q : V → Prop) [DecidablePred p] [DecidablePred q] :
    (∑ x ∈ C, (if p x then (1 : ℤ) else 0) * (if q x then 1 else 0)) =
      ((C.filter (fun x => p x ∧ q x)).card : ℤ) := by
  rw [← count_indicator C (fun x => p x ∧ q x)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

private theorem interior_neighbor (C : Finset V) (h : isClique adj C)
    (irr : ∀ v, ¬ adj v v) (a : V) (ha : a ∈ C) :
    C.filter (adj a) = C.erase a := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hm, hr⟩
    exact ⟨fun e => irr a (by simpa [e] using hr), hm⟩
  · rintro ⟨hn, hm⟩
    exact ⟨hm, h a ha x hm (Ne.symm hn)⟩

private theorem interior_common (C : Finset V) (h : isClique adj C)
    (irr : ∀ v, ¬ adj v v) (a b : V) (ha : a ∈ C) (hb : b ∈ C) :
    C.filter (fun x => adj a x ∧ adj b x) = (C.erase a).erase b := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hm, hax, hbx⟩
    exact ⟨fun e => irr b (by simpa [e] using hbx),
          fun e => irr a (by simpa [e] using hax), hm⟩
  · rintro ⟨hxB, hxA, hm⟩
    exact ⟨hm, h a ha x hm (Ne.symm hxA), h b hb x hm (Ne.symm hxB)⟩

/-- An elementary variance argument, abstracted over the moments to permit reuse. -/
theorem exact_mean_three (D : Finset V) (r : V → ℤ)
    (h1 : (∑ v ∈ D, r v) = 3 * D.card)
    (h2 : (∑ v ∈ D, r v ^ 2) = 9 * D.card) (v : V) (hv : v ∈ D) :
    r v = 3 := by
  have H : (∑ w ∈ D, (r w - 3)^2) = 0 := by
    calc
      _ = ∑ w ∈ D, (r w ^ 2 - 6 * r w + 9) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, h1,h2]
                  simp
                  ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg (r w - 3))).mp H v hv
  have h0 : r v - 3 = 0 := by exact eq_zero_of_pow_eq_zero hz
  omega

theorem clique_outside_degree_three (C : Finset V) (hC : C.card = 13)
    (h : isClique adj C) (size : Fintype.card V = 117)
    (symm : ∀ x y, adj x y ↔ adj y x) (irr : ∀ x, ¬ adj x x)
    (reg : ∀ a, (neighbors adj a).card = 36)
    (lamb : ∀ a b, adj a b → (common adj a b).card = 15)
    (v : V) (hv : v ∉ C) : (C.filter (adj v)).card = 3 := by
  classical
  let D := Finset.univ \ C
  let t : V → V → ℤ := fun a b => if adj a b then 1 else 0
  let r : V → ℤ := fun v => ∑ a ∈ C, t a v
  have hD : D.card = 104 := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, size, hC]
  have hDeg : ∀ a ∈ C, (D.filter (adj a)).card = 24 := by
    intro a ha
    have e := card_filter_split C (adj a)
    change (neighbors adj a).card = (C.filter (adj a)).card + (D.filter (adj a)).card at e
    rw [reg, interior_neighbor adj C h irr a ha, Finset.card_erase_of_mem ha, hC] at e
    omega
  have hPair : ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
      (D.filter (fun v => adj a v ∧ adj b v)).card = 4 := by
    intro a ha b hb hab
    have e := card_filter_split C (fun v => adj a v ∧ adj b v)
    change (common adj a b).card = _ + (D.filter (fun v => adj a v ∧ adj b v)).card at e
    have hmem : b ∈ C.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩
    rw [lamb a b (h a ha b hb hab), interior_common adj C h irr a b ha hb,
      Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem ha, hC] at e
    omega
  have hF : (∑ v ∈ D, r v) = 312 := by
    calc
      _ = ∑ a ∈ C, ∑ v ∈ D, t a v := by unfold r; rw [Finset.sum_comm]
      _ = ∑ a ∈ C, (24 : ℤ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [show (∑ v ∈ D, t a v) = ((D.filter (adj a)).card : ℤ) from count_indicator D (adj a), hDeg a ha]
        rfl
      _ = 312 := by simp [hC]
  have hM : (∑ v ∈ D, r v ^ 2) = 936 := by
    calc
      _ = ∑ a ∈ C, ∑ b ∈ C, ∑ v ∈ D, t a v * t b v := by
        unfold r
        simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = ∑ a ∈ C, ∑ b ∈ C, if a = b then (24 : ℤ) else 4 := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        have e := count_double D (adj a) (adj b)
        change (∑ v ∈ D, t a v * t b v) = _ at e
        rw [e]
        by_cases hab : a=b
        · subst b
          rw [if_pos rfl]
          simp [hDeg a ha]
        · rw [if_neg hab, hPair a ha b hb hab]
          rfl
      _ = ∑ a ∈ C, (72 : ℤ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← Finset.sum_erase_add _ _ ha]
        have ee : (∑ b ∈ C.erase a, if a = b then (24 : ℤ) else 4) =
            ∑ b ∈ C.erase a, (4 : ℤ) := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [if_neg (Ne.symm (Finset.mem_erase.mp hb).1)]
        simp [ee, Finset.card_erase_of_mem ha,hC]
      _ = 936 := by simp [hC]
  have hr := exact_mean_three D r (by simpa [hD] using hF) (by simpa [hD] using hM) v
      (by simp [D,hv])
  have er : r v = ((C.filter (adj v)).card : ℤ) := by
    unfold r t
    simp_rw [symm _ v]
    exact count_indicator C (adj v)
  rw [er] at hr
  exact_mod_cast hr

/-- A Delsarte coclique in the same parameter graph sees exactly three
neighbors from every vertex outside it, without spectral algebra. -/
theorem coclique_outside_degree_three (C : Finset V) (hC : C.card = 9)
    (noedges : ∀ x ∈ C, ∀ y ∈ C, ¬adj x y)
    (size : Fintype.card V = 117)
    (symm : ∀ x y, adj x y ↔ adj y x)
    (reg : ∀ a, (neighbors adj a).card = 36)
    (mu : ∀ a b, a ≠ b → ¬adj a b → (common adj a b).card = 9)
    (v : V) (hv : v ∉ C) : (C.filter (adj v)).card = 3 := by
  classical
  let D := Finset.univ \ C
  let t : V → V → ℤ := fun a b => if adj a b then 1 else 0
  let r : V → ℤ := fun v => ∑ a ∈ C, t a v
  have hD : D.card = 108 := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, size, hC]
  have noint : ∀ a ∈ C, C.filter (adj a) = ∅ := by
    intro a ha
    ext z
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun ⟨hz,e⟩ => noedges a ha z hz e
  have hDeg : ∀ a ∈ C, (D.filter (adj a)).card = 36 := by
    intro a ha
    have e := card_filter_split C (adj a)
    change (neighbors adj a).card = (C.filter (adj a)).card + (D.filter (adj a)).card at e
    rw [reg, noint a ha, Finset.card_empty, zero_add] at e
    exact e.symm
  have hPair : ∀ a ∈ C, ∀ b ∈ C, a ≠ b →
      (D.filter (fun v => adj a v ∧ adj b v)).card = 9 := by
    intro a ha b hb hab
    have e := card_filter_split C (fun v => adj a v ∧ adj b v)
    change (common adj a b).card = _ + (D.filter (fun v => adj a v ∧ adj b v)).card at e
    have hzero : C.filter (fun x => adj a x ∧ adj b x) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      exact fun ⟨hz, e, _⟩ => noedges a ha z hz e
    rw [mu a b hab (noedges a ha b hb), hzero, Finset.card_empty, zero_add] at e
    exact e.symm
  have hF : (∑ v ∈ D, r v) = 324 := by
    calc
      _ = ∑ a ∈ C, ∑ v ∈ D, t a v := by unfold r; rw [Finset.sum_comm]
      _ = ∑ a ∈ C, (36 : ℤ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [show (∑ v ∈ D, t a v) = ((D.filter (adj a)).card : ℤ) from count_indicator D (adj a), hDeg a ha]
        rfl
      _ = 324 := by simp [hC]
  have hM : (∑ v ∈ D, r v ^ 2) = 972 := by
    calc
      _ = ∑ a ∈ C, ∑ b ∈ C, ∑ v ∈ D, t a v * t b v := by
        unfold r
        simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = ∑ a ∈ C, ∑ b ∈ C, if a = b then (36 : ℤ) else 9 := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        have e := count_double D (adj a) (adj b)
        change (∑ v ∈ D, t a v * t b v) = _ at e
        rw [e]
        by_cases hab : a=b
        · subst b
          rw [if_pos rfl]
          simp [hDeg a ha]
        · rw [if_neg hab, hPair a ha b hb hab]
          rfl
      _ = ∑ a ∈ C, (108 : ℤ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← Finset.sum_erase_add _ _ ha]
        have ee : (∑ b ∈ C.erase a, if a = b then (36 : ℤ) else 9) =
            ∑ b ∈ C.erase a, (9 : ℤ) := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [if_neg (Ne.symm (Finset.mem_erase.mp hb).1)]
        simp [ee, Finset.card_erase_of_mem ha,hC]
      _ = 972 := by simp [hC]
  have hr := exact_mean_three D r (by simpa [hD] using hF) (by simpa [hD] using hM) v
      (by simp [D,hv])
  have er : r v = ((C.filter (adj v)).card : ℤ) := by
    unfold r t
    simp_rw [symm _ v]
    exact count_indicator C (adj v)
  rw [er] at hr
  exact_mod_cast hr

/-- Any fixed edge belongs to at most one 13-clique. -/
theorem thirteen_clique_edge_unique (C D : Finset V) (hc : C.card = 13) (hd : D.card = 13)
    (hC : isClique adj C) (hD : isClique adj D) (size : Fintype.card V = 117)
    (symm : ∀ x y, adj x y ↔ adj y x) (irr : ∀ x, ¬ adj x x)
    (reg : ∀ a, (neighbors adj a).card = 36)
    (lamb : ∀ a b, adj a b → (common adj a b).card = 15)
    {x y : V} (hxy : x ≠ y)
    (hxC : x ∈ C) (hyC : y ∈ C) (hxD : x ∈ D) (hyD : y ∈ D) : C = D := by
  classical
  by_contra hdif
  have hns : ¬ D ⊆ C := by
    intro h
    exact hdif ((Finset.eq_of_subset_of_card_le h (by omega)).symm)
  obtain ⟨z, hzD, hzC⟩ := Finset.not_subset.mp hns
  have hone : (C ∩ D).card ≤ 3 := by
    have hsub : C ∩ D ⊆ C.filter (adj z) := by
      intro u hu
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_filter.mpr ⟨ha, hD z hzD u hb (fun e => hzC (e ▸ ha))⟩
    exact (Finset.card_le_card hsub).trans
      (clique_outside_degree_three adj C hc hC size symm irr reg lamb z hzC).le
  let U := C ∪ D
  have hcU := Finset.card_union_add_card_inter C D
  change U.card + (C ∩ D).card = C.card + D.card at hcU
  have hxU : x ∈ U := Finset.mem_union_left D hxC
  have hyU : y ∈ U := Finset.mem_union_left D hyC
  have hye : y ∈ U.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy,hyU⟩
  have hsub : (U.erase x).erase y ⊆ common adj x y := by
    intro z hz
    obtain ⟨hzy, hzx, hz⟩ := by
      simpa only [Finset.mem_erase] using hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        hC x hxC z hz (Ne.symm hzx), hC y hyC z hz (Ne.symm hzy)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        hD x hxD z hz (Ne.symm hzx), hD y hyD z hz (Ne.symm hzy)⟩
  have hab := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hye, Finset.card_erase_of_mem hxU, lamb x y (hC x hxC y hyC hxy)] at hab
  omega

/-- Numerical core of the one-missing-line completion: 13 total defects and all
12-edge deficit neighbourhoods remain inside the defect support. -/
theorem thirteen_defects_single (D : Finset V) (missing : V → ℕ)
    (hpositive : ∀ v ∈ D, 1 ≤ missing v)
    (htotal : ∑ v ∈ D, missing v = 13)
    (hdegree : ∀ v ∈ D, 12*missing v ≤ D.card-1) :
    D.card = 13 ∧ ∀ v ∈ D, missing v = 1 := by
  have hcard : D.card ≤ 13 := by
    calc
      _ = ∑ v ∈ D, (1:ℕ) := by simp
      _ ≤ ∑ v ∈ D, missing v := Finset.sum_le_sum hpositive
      _ = 13 := htotal
  have hx : ∀ v ∈ D, missing v = 1 := by
    intro v hv
    have d := hdegree v hv
    have e := hpositive v hv
    omega
  refine ⟨?_, hx⟩
  have res : (∑ v ∈ D, missing v) = ∑ v ∈ D, (1:ℕ) :=
    Finset.sum_congr rfl hx
  simpa [htotal] using res.symm

#print axioms clique_outside_degree_three
#print axioms thirteen_clique_edge_unique
#print axioms coclique_outside_degree_three
#print axioms thirteen_defects_single
end
end ForcedExternal
