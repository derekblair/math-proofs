import MathProofs.HasseJump.AnchorOrder
import MathProofs.HasseJump.StarRadius
import MathProofs.HasseJump.ModulatorReduction

/-! # Deriving the star promise from the numbered generator graph

Only a private predecessor changes its centre. Roots with no predecessors
and all dummy leaves are isolated after deleting the anchor prefix.
-/

namespace HasseJump.AnchorOrder
open HasseTreedepth Finset

variable (q : Data)

def anchors := deletionSet (size q) (List.range q.1)

theorem mem_anchors (x : Fin (size q)) : x ∈ anchors q ↔ x.val < q.1 := by
  simp [anchors,deletionSet]

theorem anchors_card : (anchors q).card = q.1 := by
  have le : q.1 ≤ size q := by unfold size cutoff; omega
  rw [← card_range q.1]
  refine card_bij (fun x _ => x.val) ?_ ?_ ?_
  · exact fun x hx => mem_range.mpr ((mem_anchors q x).mp hx)
  · exact fun _ _ _ _ e => Fin.ext e
  · intro i hi
    have h := mem_range.mp hi
    exact ⟨⟨i,lt_of_lt_of_le h le⟩,(mem_anchors q _).mpr h,rfl⟩

theorem valid : Modulator.ValidList (size q) (List.range q.1) := by
  refine ⟨fun i hi => ?_,by rw [List.length_range]; exact (anchors_card q).symm⟩
  have := List.mem_range.mp hi
  unfold size cutoff
  omega

private def root (x : Fin (size q)) : Fin (size q) :=
  if h : cutoff q ≤ x.val ∧ q.1 ≤ owner q x.val ∧ owner q x.val < cutoff q then
    ⟨owner q x.val,lt_of_lt_of_le h.2.2 (Nat.le_add_right _ _)⟩
  else x

private theorem root_spec (x : Fin (size q)) (hx : x ∉ anchors q) :
    root q x ∉ anchors q ∧
      (x = root q x ∨ Covers (code q).rel x (root q x)) := by
  by_cases h : cutoff q ≤ x.val ∧ q.1 ≤ owner q x.val ∧ owner q x.val < cutoff q
  · rw [root,dite_eq_left h]
    have a := Nat.le_of_not_lt (mt (mem_anchors q x).mpr hx)
    let y : Fin (size q) := ⟨owner q x.val,lt_of_lt_of_le h.2.2 (Nat.le_add_right _ _)⟩
    exact ⟨mt (mem_anchors q y).mp (Nat.not_lt.mpr h.2.1),
      Or.inr ((residual q (x := x) (y := y) a h.2.1).mpr ⟨h.1,h.2.2,rfl⟩)⟩
  · rw [root,dite_eq_right h]
    exact ⟨hx,Or.inl rfl⟩

private theorem spoke {x y : Fin (size q)} (hx : x ∉ anchors q) (hy : y ∉ anchors q)
    (a : Covers (code q).rel x y) : root q x = y ∧ root q y = y := by
  have l := Nat.le_of_not_lt (mt (mem_anchors q x).mpr hx)
  have r := Nat.le_of_not_lt (mt (mem_anchors q y).mpr hy)
  obtain ⟨u,v,e⟩ := (residual q l r).mp a
  have isLeaf : cutoff q ≤ x.val ∧ q.1 ≤ owner q x.val ∧ owner q x.val < cutoff q :=
    ⟨u,e.symm ▸ r,e.symm ▸ v⟩
  have notLeaf : ¬ (cutoff q ≤ y.val ∧ q.1 ≤ owner q y.val ∧ owner q y.val < cutoff q) :=
    fun h => v.not_ge h.1
  rw [root,root,dite_eq_left isLeaf,dite_eq_right notLeaf]
  exact ⟨Fin.ext e,rfl⟩

def stars : StarDeletion (HasseAdj (code q).rel) (anchors q) where
  center := root q
  survives x h := (root_spec q x h).1
  fixed x h := by
    obtain ⟨live,eq|a⟩ := root_spec q x h
    · exact congrArg (root q) eq.symm
    · exact (spoke q h live a).2
  spoke x h ne := Or.inl ((root_spec q x h).2.resolve_left ne)
  edge x y hx hy e := by
    rcases e with a | a
    · obtain ⟨u,v⟩ := spoke q hx hy a
      exact ⟨u.trans v.symm,Or.inr v.symm⟩
    · obtain ⟨u,v⟩ := spoke q hy hx a
      exact ⟨v.trans u.symm,Or.inl v.symm⟩

theorem uniform : (stars q).Uniform (fun _ => true) :=
  fun x hx ne => (root_spec q x hx).2.resolve_left ne

def source : Modulator.Source :=
  ⟨(order q,List.range q.1),valid q,⟨stars q⟩⟩

end HasseJump.AnchorOrder
