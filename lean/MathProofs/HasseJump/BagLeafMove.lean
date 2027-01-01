import MathProofs.HasseJump.BagLeafDecision

/-! # Moving a row through a load comparison

Increasing a bound preserves any step. Repeating a target entry lets it
absorb two actual positions. For a step that advances only the target,
duplicate the current actual bag. The latter operation preserves the
entire row, including all names in hidden branches.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k i j : ℕ} {G : Fin n → Fin n → Bool} {U A B C : Area n}
  {s t a b : Target n} {L R L' R' : Rows n} {v : Row n}

theorem choices_le (le : i ≤ j) : choices U A k C i ⊆ choices U A k C j := by
  intro W m
  obtain ⟨sub,mask,w,small⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨sub,mask,w.trans le,small⟩

theorem merge_le (le : i ≤ j) (l : L ⊆ L') (r : R ⊆ R') :
    mergeRows G U A k C i L R ⊆ mergeRows G U A k C j L' R' := by
  intro w m
  simp only [mergeRows,mem_biUnion] at m ⊢
  obtain ⟨W,h,x,hx,y,hy,c⟩ := m
  exact ⟨W,choices_le le h,x,l hx,y,r hy,c⟩

theorem push_le (le : i ≤ j) (l : L ⊆ L') :
    pushRows G U A k (hidden G U k) C i L ⊆ pushRows G U A k (hidden G U k) C j L' :=
  mount_mono (merge_le le l subset_rfl)

theorem push_closed (sym : ∀ x y, G x y = G y x) :
    pushRows G U A k (hidden G U k) C i (targetRows G U A k (.fork C i s t)) ⊆
      targetRows G U A k (.fork C i s t) := by
  have start := real_fork sym (full_sound (U := U) (A := A) (k := k) sym s)
    (full_sound sym t) C i
  exact rounds_closed (push_sound sym start (3^U.card+1)).card

theorem lift_rounds (sym : ∀ x y, G x y = G y x) (le : i ≤ j)
    (h : L ⊆ targetRows G U A k (.fork C j s t)) (d : ℕ) :
    rounds (pushRows G U A k (hidden G U k) C i) L d ⊆ targetRows G U A k (.fork C j s t) := by
  induction d with
  | zero => exact h
  | succ d ih => exact union_subset ih ((push_le le ih).trans (push_closed sym))

theorem fork_le (sym : ∀ x y, G x y = G y x) (le : i ≤ j)
    (l : targetRows G U A k s ⊆ targetRows G U A k a)
    (r : targetRows G U A k t ⊆ targetRows G U A k b) :
    targetRows G U A k (.fork C i s t) ⊆ targetRows G U A k (.fork C j a b) := by
  apply lift_rounds sym le
  conv_rhs => rw [targetRows,fullRows]
  exact (mount_mono (G := G) (U := U) (A := A) (H := hidden G U k)
    (merge_le (G := G) (U := U) (A := A) (k := k) (C := C) le l r)).trans (rounds_start _ _ _)

theorem absorb (sym : ∀ x y, G x y = G y x) (le : i ≤ j)
    (l : targetRows G U A k s ⊆ targetRows G U A k (.fork C j a b)) :
    targetRows G U A k (.fork C i s (.tip ∅ 0)) ⊆ targetRows G U A k (.fork C j a b) := by
  apply lift_rounds sym le
  exact (push_le (C := C) (G := G) (U := U) (A := A) (k := k) le l).trans (push_closed sym)

theorem Fixed.root {g : GuideTree n} {u : Target n} (h : Fixed U A k u g) :
    match u with
    | .tip D d | .fork D d _ _ => g.bag ∈ choices U A k D d := by
  induction h with
  | tip m => exact m
  | fork m => exact m
  | @hide s _ _ _ _ _ ih => cases s <;> exact ih

theorem root_choice (sym : ∀ x y, G x y = G y x)
    (m : v ∈ targetRows G U A k (.fork C i s t)) : v.1 ∈ choices U A k C i := by
  obtain ⟨g,⟨u,e,f⟩,_,rfl⟩ := (mem_fullRows sym).mp m
  cases e <;> exact f.root

theorem duplicate (sym : ∀ x y, G x y = G y x) (m : v ∈ targetRows G U A k s)
    (ok : v.1 ∈ choices U A k C j) :
    v ∈ targetRows G U A k (.fork C j s (.tip ∅ 0)) := by
  obtain ⟨g,_,h,rfl⟩ := (mem_fullRows sym).mp m
  have padding : row (GuideTree.tip ∅) ∈ targetRows G U A k (.tip ∅ 0) :=
    (mem_fullRows sym).mpr ⟨_,⟨_,.tip ∅ 0,.tip (by simp [choices])⟩,
      Valid.tip (empty_subset _),rfl⟩
  have can := (child_valid h.1 h.2.1 inter_subset_left h.2.2).2
  have pair : row g ∈ combine G U g.bag (row g) (row (.tip ∅)) := by
    have pad : allows G U g.bag (row (.tip ∅)) = true := by
      simp [allows,row,GuideTree.names]
    rw [combine,ite_eq_left ⟨can,pad,by simp [row,GuideTree.names]⟩]
    simp [row,GuideTree.names,union_eq_right.mpr g.bag_subset_names]
  unfold targetRows
  rw [fullRows]
  apply rounds_start
  apply mount_start
  exact mem_biUnion.mpr ⟨_,ok,mem_biUnion.mpr ⟨_,m,mem_biUnion.mpr ⟨_,padding,pair⟩⟩⟩

end HasseJump.Frontier.Detour.Leaf
