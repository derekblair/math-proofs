import MathProofs.HasseJump.BagLeafCatalogue

/-! # Pruning children without a new boundary name

Work with rows before taking repetitions or shortening words. If neither
child introduces a boundary name the entire tree can hang from a tip.
If only one does, retain it on the left and attach the other at the fork.
Both operations keep the root bag and the union of names exactly.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n}
  {s t : Target n} {g l r : GuideTree n} {v w : Row n}

def raw (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) :=
  fixedRows G U A k (hidden G U k) s

def Pruned (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (v : Row n) :=
  ∃ q : Shape n, q ≠ .pad ∧ q.clean = true ∧ q.mask = v.1 ∩ A ∧ q.names = v.2 ∩ A ∧
    ∃ s, Labels k false q s ∧ v ∈ raw G U A k s

theorem raw_graft (sym : ∀ x y, G x y = G y x) (m : v ∈ raw G U A k s)
    (sh : Small k g) (hg : Valid G U g) (mask : g.names ∩ A ⊆ v.1)
    (c : w ∈ combine G U v.1 v (row g)) : w ∈ raw G U A k s := by
  obtain ⟨u,_,hu,rfl⟩ := (mem_fixedRows sym).mp m
  obtain ⟨h,rfl⟩ := (combine_iff sym (u.bag_subset_names.trans hu.1) hu hg).mp c
  exact fixed_hide sym m sh mask h

theorem exact_choice (sub : B ⊆ U) (small : B.card ≤ k+1) :
    B ∈ choices U A k (B ∩ A) (B \ A).card :=
  mem_filter.mpr ⟨mem_powerset.mpr sub,rfl,le_rfl,small⟩

theorem raw_tip (sub : B ⊆ U) (small : B.card ≤ k+1) :
    (B,B) ∈ raw G U A k (.tip (B ∩ A) (B \ A).card) := by
  unfold raw
  rw [fixedRows]
  apply mount_start
  rw [table]
  exact mem_image.mpr ⟨_,exact_choice sub small,rfl⟩

theorem raw_join {i : ℕ} {C : Area n} {z : Row n}
    (m : B ∈ choices U A k C i) (a : v ∈ raw G U A k s) (b : w ∈ raw G U A k t)
    (c : z ∈ combine G U B v w) : z ∈ raw G U A k (.fork C i s t) := by
  unfold raw
  rw [fixedRows]
  apply mount_start
  exact mem_biUnion.mpr ⟨_,m,mem_biUnion.mpr ⟨_,a,mem_biUnion.mpr ⟨_,b,c⟩⟩⟩

theorem prune_tip (sym : ∀ x y, G x y = G y x) (sm : Small k g) (h : Valid G U g)
    (off : g.names ∩ A ⊆ g.bag) : Pruned G U A k (row g) := by
  have small := sm g.bag (by cases g <;> simp [GuideTree.bag,GuideTree.bags])
  have eq : g.bag ∩ A = g.names ∩ A :=
    Subset.antisymm (inter_subset_inter g.bag_subset_names subset_rfl)
      (fun _ hx => mem_inter.mpr ⟨off hx,(mem_inter.mp hx).2⟩)
  have cap := card_sdiff_add_card_inter g.bag A
  refine ⟨.tip (g.bag ∩ A),by simp,rfl,rfl,eq,_,.tip (i := (g.bag \ A).card) (by omega),?_⟩
  refine raw_graft sym (raw_tip (g.bag_subset_names.trans h.1) small) sm h off ?_
  have can := (child_valid h.1 h.2.1 inter_subset_left h.2.2).2
  have stay : allows G U g.bag (g.bag,g.bag) = true := by simp [allows]
  rw [combine,ite_eq_left ⟨stay,can,inter_subset_left⟩]
  simp [row,union_eq_right.mpr g.bag_subset_names]

theorem prune_one (sym : ∀ x y, G x y = G y x) {i : ℕ} {C : Area n}
    (m : B ∈ choices U A k C i) (a : row l ∈ raw G U A k s)
    (sh : Small k r) (hr : Valid G U r) (off : r.names ∩ A ⊆ B)
    (al : allows G U B (row l) = true) (ar : allows G U B (row r) = true)
    (apart : l.names ∩ r.names ⊆ B) :
    (B,B ∪ (l.names ∪ r.names)) ∈ raw G U A k (.fork C i s (.tip ∅ 0)) := by
  have pad : ((∅,∅) : Row n) ∈ raw G U A k (.tip ∅ 0) := by
    simpa using (raw_tip (G := G) (A := A) (k := k) (empty_subset U) (by simp))
  have fresh : allows G U B (∅,∅) = true := by simp [allows]
  have one : (B,B ∪ l.names) ∈ combine G U B (row l) (∅,∅) := by
    rw [combine,ite_eq_left ⟨al,fresh,by simp⟩]
    simp [row]
  refine raw_graft sym (raw_join m a pad one) sh hr off ?_
  have allow : allows G U B (B,B ∪ l.names) = true := by
    rw [allows,decide_eq_true_eq] at al ⊢
    refine ⟨inter_subset_left,?_⟩
    intro x hx y hy e
    obtain ⟨inU,out⟩ := mem_sdiff.mp hx
    exact mem_union_right _ (al.2 x (mem_sdiff.mpr
      ⟨(mem_union.mp inU).resolve_left out,out⟩) y hy e)
  have share : (B ∪ l.names) ∩ r.names ⊆ B := by
    intro x hx
    obtain ⟨m,z⟩ := mem_inter.mp hx
    exact (mem_union.mp m).elim id (fun p => apart (mem_inter.mpr ⟨p,z⟩))
  rw [combine,ite_eq_left ⟨allow,ar,share⟩]
  simp [row,union_assoc]

end HasseJump.Frontier.Detour.Leaf
