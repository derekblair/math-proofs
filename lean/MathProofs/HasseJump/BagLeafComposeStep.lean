import MathProofs.HasseJump.BagLeafInteriorRead

/-! # Recovering branches suppressed by a projection

An inactive successor may still carry an arbitrary small decomposition.
Recover the whole row, including its private names, without spending
another load entry. With just one active successor it becomes the left
child of the retained fork, irrespective of its original side.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset

variable {n k i : ℕ} {G : Fin n → Fin n → Bool} {U A B C V : Area n}
  {x y : Row n} {s t : Target n} {p q : Slot n}

/-- Off the retained tree the only extra requirement is at the attachment. -/
def Branch (G : Fin n → Fin n → Bool) (U A B : Area n) (k : ℕ) (x : Row n) :
    Slot n → Prop
  | none => x ∈ hidden G U k ∧ x.2 ∩ A ⊆ B
  | some u => x ∈ targetRows G U A k u

theorem row_hidden (sym : ∀ a b, G a b = G b a) (m : x ∈ targetRows G U A k s) :
    x ∈ hidden G U k := by
  obtain ⟨g,⟨_,_,f⟩,v,rfl⟩ := (mem_fullRows sym).mp m
  exact hidden_complete sym f.small v

theorem row_attach (sym : ∀ a b, G a b = G b a)
    (m : (B,V) ∈ targetRows G U A k s) (d : Branch G U A B k y none)
    (ok : allows G U B y = true) (apart : V ∩ y.2 ⊆ B) :
    (B,V ∪ y.2) ∈ targetRows G U A k s := by
  obtain ⟨g,f,v,eq⟩ := (mem_fullRows sym).mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨sh,off⟩ := d
  obtain ⟨h,sm,w,rfl⟩ := (mem_hidden sym).mp sh
  have self := (child_valid v.1 v.2.1 inter_subset_left v.2.2).2
  refine (mem_fullRows sym).mpr ⟨_,f.hide sm off,
    (valid_fork sym).mpr ⟨g.bag_subset_names.trans v.1,v,w,self,ok,apart⟩,Prod.ext rfl ?_⟩
  exact (union_eq_right.mpr (g.bag_subset_names.trans subset_union_left)).symm

theorem row_terminal (m : B ∈ choices U A k C i) :
    (B,B) ∈ targetRows G U A k (.tip C i) := by
  rw [targetRows,fullRows,fixedRows]
  apply mount_start
  rw [table]
  exact mem_image.mpr ⟨_,m,rfl⟩

theorem row_fork (m : B ∈ choices U A k C i)
    (l : x ∈ targetRows G U A k s) (r : y ∈ targetRows G U A k t)
    (a : allows G U B x = true) (b : allows G U B y = true)
    (apart : x.2 ∩ y.2 ⊆ B) :
    (B,B ∪ (x.2 ∪ y.2)) ∈ targetRows G U A k (.fork C i s t) := by
  rw [targetRows,fullRows]
  apply rounds_start
  apply mount_start
  refine mem_biUnion.mpr ⟨_,m,mem_biUnion.mpr ⟨_,l,mem_biUnion.mpr ⟨_,r,?_⟩⟩⟩
  rw [combine,ite_eq_left ⟨a,b,apart⟩]
  exact mem_singleton_self _

theorem row_single (sym : ∀ a b, G a b = G b a) (m : B ∈ choices U A k C i)
    (l : x ∈ targetRows G U A k s) (r : Branch G U A B k y none)
    (a : allows G U B x = true) (b : allows G U B y = true)
    (apart : x.2 ∩ y.2 ⊆ B) :
    (B,B ∪ (x.2 ∪ y.2)) ∈ targetRows G U A k (.fork C i s (.tip ∅ 0)) := by
  have pad : (∅,∅) ∈ targetRows G U A k (.tip ∅ 0) := row_terminal (by simp [choices])
  have h : (B,B ∪ x.2) ∈ targetRows G U A k (.fork C i s (.tip ∅ 0)) := by
    simpa only [union_empty] using row_fork m l pad a (by simp [allows]) (by simp)
  rw [← union_assoc]
  apply row_attach sym h r b
  rw [union_inter_distrib_right]
  exact union_subset inter_subset_left apart

theorem expand_row (sym : ∀ a b, G a b = G b a) (m : B ∈ choices U A k C i)
    (l : Branch G U A B k x p) (r : Branch G U A B k y q)
    (a : allows G U B x = true) (b : allows G U B y = true)
    (apart : x.2 ∩ y.2 ⊆ B) :
    (B,B ∪ (x.2 ∪ y.2)) ∈ targetRows G U A k (expandAt C i p q) := by
  cases p with
  | none =>
    cases q with
    | none =>
      have h := row_attach sym (row_terminal m) l a inter_subset_left
      rw [← union_assoc]
      apply row_attach sym h r b
      rw [union_inter_distrib_right]
      exact union_subset inter_subset_left apart
    | some t =>
      rw [union_comm x.2]
      exact row_single (s := t) sym m r l b a (by rw [inter_comm]; exact apart)
  | some s =>
    cases q with
    | none => exact row_single (s := s) sym m l r a b apart
    | some t => exact row_fork (s := s) (t := t) m l r a b apart

end HasseJump.Frontier.Detour.Leaf.Port.Interior
