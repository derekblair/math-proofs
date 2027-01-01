import MathProofs.HasseJump.CliqueBagStep
import MathProofs.HasseJump.ExpressionHasse

/-! # A width bound using the least undirected palette

Only existence of the expression enters the bound. No part of the
solver needs the expression, its size or the threshold.
-/

namespace HasseJump.Clique.Biclique
open Finset Frontier HasseTreedepth Param

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V] [Fintype K]
  {G : V → V → Prop} {d : ℕ} {t u : Term V K}

theorem base (thin : Thin G d) (twins : t.Twins G) (size : t.verts.card ≤ d) :
    Ready G d t := by
  have no : core d t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v h
    have le : group t (t.color v) ⊆ t.verts := filter_subset _ _
    exact (mem_core.mp h).2.not_ge ((card_le_card le).trans size)
  unfold Ready
  rw [no]
  apply single
  have h := rim_small thin twins
  unfold limit
  omega

theorem unary (symm : ∀ x y, G x y → G y x) (thin : Thin G d)
    (top : t.Twins G) (child : u.Twins G) (support : t.verts = u.verts)
    (large : core d u ⊆ core d t) (i : K) (ok : Ready G d u) : Ready G d t := by
  let r : Term V K := .empty i
  have empty : r.verts = ∅ := rfl
  have twins : r.Twins G := by
    intro v hv
    rw [empty] at hv
    exact (notMem_empty _ hv).elim
  refine step symm thin top child twins (by rw [empty,union_empty,support])
    (fun x _ h => notMem_empty x (show x ∈ (∅ : Finset V) from h)) large ?_ ok
    (base thin twins (by rw [empty,card_empty]; exact Nat.zero_le _))
  intro x hx
  exact (notMem_empty x (show x ∈ (∅ : Finset V) from (mem_core.mp hx).1)).elim

theorem build (pos : 0 < d) (symm : ∀ x y, G x y → G y x) (thin : Thin G d)
    (h : t.Context false G) : Ready G d t := by
  induction t with
  | empty i => exact base thin h.outside (by simp [Term.verts])
  | leaf x i => exact base thin h.outside (by rw [Term.verts,card_singleton]; exact pos)
  | link i j t ih =>
    exact unary symm thin h.outside h.link.outside rfl (fun _ m => m) i (ih h.link)
  | paint i j t ih =>
    refine unary symm thin h.outside h.paint.outside rfl ?_ i (ih h.paint)
    exact grow d (fun _ m => m) (fun _ _ _ _ e => congrArg (Term.recode i j) e)
  | fork l r il ir =>
    have dis : ∀ x ∈ l.verts, x ∉ r.verts := h.valid.2.2
    refine step symm thin h.outside h.left.outside h.right.outside rfl dis ?_ ?_
      (il h.left) (ir h.right)
    · refine grow d (fun _ hx => mem_union_left _ hx) ?_
      intro x hx y hy e
      simp only [Term.color,if_pos hx,if_pos hy,e]
    · refine grow d (fun _ hx => mem_union_right _ hx) ?_
      intro x hx y hy e
      have nx : x ∉ l.verts := fun m => dis x m hx
      have ny : y ∉ l.verts := fun m => dis y m hy
      simp only [Term.color,if_neg nx,if_neg ny,e]

theorem width (pos : 0 < d) (symm : ∀ x y, G x y → G y x)
    (thin : Thin G d) (h : t.Presents false G) :
    treewidth G ≤ limit (Fintype.card K) d - 1 := by
  obtain ⟨T,full,_,small⟩ := build pos symm thin h.context
  have cover : core d t ∪ rim G d t = univ := eq_univ_of_forall fun x => local_mem (h.2.1 x)
  rw [cover] at full
  have ok : BagTree.Valid G T (limit (Fintype.card K) d - 1) :=
    ⟨full,fun p => (small p).trans (by omega)⟩
  exact Nat.sInf_le (s := {w | TreewidthLE G w}) ok.treewidth

theorem hasse (P : Poset) (pos : 0 < d) (thin : Thin (HasseAdj P.code.rel) d) :
    treewidth (HasseAdj P.code.rel) ≤ limit (Search.coverWidth P) d - 1 := by
  obtain ⟨_,_,t,ht,_⟩ := Search.cover_spec P
  have h := width (G := HasseAdj P.code.rel) (t := t) pos (fun _ _ e => Or.symm e) thin ht
  rw [Fintype.card_fin] at h
  exact h

end HasseJump.Clique.Biclique
