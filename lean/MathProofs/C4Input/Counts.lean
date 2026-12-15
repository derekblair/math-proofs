import MathProofs.C4Input.Plane

/-! Counting ordered switches by their first flag, then by either endpoint. -/

noncomputable section
namespace C4Input

open Configuration Finset
open scoped Classical

variable (P : Type) [Membership P P]

abbrev Edge := {z : P × P // z.1 ∈ z.2}

variable {P}
abbrev pt (e : Edge P) := e.val.1
abbrev ln (e : Edge P) := e.val.2

def Legal (a b : Edge P) : Prop := pt b ∉ ln a ∧ pt a ∉ ln b

theorem Legal.ne {a b : Edge P} (h : Legal a b) : a ≠ b := by
  rintro rfl
  exact h.1 a.property

abbrev Switch (P : Type) [Membership P P] :=
  {z : Edge P × Edge P // Legal z.1 z.2}

abbrev first (s : Switch P) := s.val.1
abbrev second (s : Switch P) := s.val.2

def Hits (s : Switch P) (e : Edge P) := first s = e ∨ second s = e

variable [ProjectivePlane P P] [Fintype P]

theorem countEdges : Fintype.card (Edge P) = edges P := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun x y : P => x ∈ y)),
    Fintype.card_sigma]
  simp [degrees, edges]

private theorem offLine (l : P) : Fintype.card {x : P // x ∉ l} = q P ^ 2 := by
  rw [Fintype.card_subtype_compl (fun x : P => x ∈ l), dualDegrees, sides]
  omega

private theorem avoiding (a : Edge P) (x : {x : P // x ∉ ln a}) :
    Fintype.card {l : {l : P // x.val ∈ l} // pt a ∉ l.val} = q P := by
  have hne : x.val ≠ pt a := fun h => x.property (h.symm ▸ a.property : x.val ∈ ln a)
  obtain ⟨l, h, hu⟩ := HasLines.existsUnique_line P P x.val (pt a) hne
  have one : Fintype.card {j : {j : P // x.val ∈ j} // pt a ∈ j.val} = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨l, h.1⟩, h.2⟩, fun j => ?_⟩
    exact Subtype.ext (Subtype.ext (hu j.val.val ⟨j.val.property, j.property⟩))
  rw [Fintype.card_subtype_compl (fun j : {j : P // x.val ∈ j} => pt a ∈ j.val),
    one, degrees, Nat.add_sub_cancel]

theorem partners (a : Edge P) : Fintype.card {b : Edge P // Legal a b} = q P ^ 3 := by
  let f : {b : Edge P // Legal a b} ≃
      Σ x : {x : P // x ∉ ln a}, {l : {l : P // x.val ∈ l} // pt a ∉ l.val} :=
    { toFun := fun b => ⟨⟨pt b.val, b.property.1⟩, ⟨ln b.val, b.val.property⟩, b.property.2⟩
      invFun := fun z => ⟨⟨(z.1.val, z.2.val.val), z.2.val.property⟩, z.1.property, z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr f, Fintype.card_sigma]
  simp only [avoiding a, sum_const, card_univ, offLine, smul_eq_mul]
  ring

theorem countSwitches : Fintype.card (Switch P) = edges P * q P ^ 3 := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (Legal (P := P))),
    Fintype.card_sigma]
  simp [partners, countEdges]

theorem marginal (e : Edge P) :
    #{s : Switch P | Hits s e} = 2 * q P ^ 3 := by
  let A : Finset (Switch P) := {s : Switch P | first s = e}
  let B : Finset (Switch P) := {s : Switch P | second s = e}
  have ha : A.card = q P ^ 3 := by
    rw [← partners e, Fintype.card_subtype]
    exact card_bij' (fun s _ => second s) (fun b h => ⟨(e,b), (mem_filter.mp h).2⟩)
      (fun s h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2 ▸ s.property⟩)
      (fun _ _ => mem_filter.mpr ⟨mem_univ _, rfl⟩)
      (fun s h => Subtype.ext (Prod.ext (mem_filter.mp h).2.symm rfl)) (fun _ _ => rfl)
  let rev : Switch P → Switch P :=
    fun s => ⟨(second s, first s), s.property.2, s.property.1⟩
  have hb : B.card = A.card :=
    card_bij' (fun s _ => rev s) (fun s _ => rev s)
      (fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩)
      (fun _ h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun s ha' hb' => s.property.ne ?_
    exact (mem_filter.mp ha').2.trans (mem_filter.mp hb').2.symm
  have hu : (univ.filter fun s : Switch P => Hits s e) = A ∪ B := by
    apply Finset.ext
    intro s
    rw [mem_filter, mem_union, show s ∈ A ↔ _ from mem_filter, show s ∈ B ↔ _ from mem_filter]
    simp [Hits]
  rw [hu, card_union_of_disjoint hd, hb, ha, two_mul]

end C4Input
