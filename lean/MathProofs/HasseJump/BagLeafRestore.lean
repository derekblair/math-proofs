import MathProofs.HasseJump.BagLeafTrim

/-! # Reading an optional union by one directory call

In a stored receipt each retained fork pays for two attachments and
one fork of its own. A requested extension may add another attachment
at the top. This extra allowance is consumed at the next retained fork.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k d : ℕ} {G : Fin n → Fin n → Bool} {U A B D F : Area n}
  {s : Target n} {p : Receipt n} {H : Reader n} {v : Row n}

structure Sized (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n)
    (d extra : ℕ) (v : Row n) (p : Receipt n) : Prop where
  good : Receipt.Good G U A k s v p
  retained : forks p.retained ≤ d
  cost : forks p.tree ≤ forks p.retained * (2 * U.card + 3) + extra

def Stored (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n)
    (d : ℕ) (v : Row n) (p : Receipt n) :=
  v = key G U s v.1 ∧ Sized G U A k s d 0 v p

theorem Stored.weaken {d' : ℕ} (h : Stored G U A k s d v p) (le : d ≤ d') :
    Stored G U A k s d' v p :=
  ⟨h.1,h.2.good,h.2.retained.trans le,h.2.cost⟩

def restore (H : Reader n) (v : Row n) (p : Receipt n) (F : Area n) : Receipt n :=
  if F = v.2 then p else Receipt.attach v.1 p (H.read v.1 (v.1 ∪ (F \ v.2)))

theorem restore_spec (sym : ∀ x y, G x y = G y x) (ok : Reader.Sound G U k H)
    (h : Sized G U A k s d 0 (B,D) p) (pass : extendible H.test A B D F = true) :
    Sized G U A k s d (U.card+1) (B,F) (restore H (B,D) p F) := by
  obtain ⟨good,small,cost⟩ := h
  simp only [restore]
  split
  · rename_i same
    subst F
    exact ⟨good,small,by omega⟩
  obtain ⟨e,f,a,v,eq⟩ := good
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rw [extendible,decide_eq_true_eq] at pass
  obtain ⟨sub,keep,test⟩ := pass
  let t := H.read p.tree.bag (p.tree.bag ∪ (F \ p.tree.names))
  obtain ⟨⟨sm,w,eu⟩,bound⟩ := ok.2 _ _ test
  have rb : p.tree.bag = t.bag := (Prod.mk.inj eu).1
  have names : t.names = p.tree.bag ∪ (F \ p.tree.names) := (Prod.mk.inj eu).2.symm
  have mask : t.names ∩ A ⊆ p.tree.bag := by
    rw [names]
    intro x hx
    obtain ⟨i,j⟩ := mem_inter.mp hx
    rcases mem_union.mp i with b | extra
    · exact b
    obtain ⟨u,off⟩ := mem_sdiff.mp extra
    exact (off (keep (mem_inter.mpr ⟨u,j⟩))).elim
  have meet : p.tree.names ∩ t.names ⊆ p.tree.bag := by
    rw [names]
    intro x hx
    obtain ⟨i,j⟩ := mem_inter.mp hx
    exact (mem_union.mp j).resolve_right (fun h => (mem_sdiff.mp h).2 i)
  have left := (child_valid v.1 v.2.1 inter_subset_left v.2.2).2
  have right : allows G U p.tree.bag (row t) = true := by
    rw [rb]
    exact (child_valid w.1 w.2.1 inter_subset_left w.2.2).2
  refine ⟨⟨e,f,.hide a sm mask,(valid_fork sym).mpr
    ⟨p.tree.bag_subset_names.trans v.1,v,w,left,right,meet⟩,Prod.ext rfl ?_⟩,small,?_⟩
  · change F = p.tree.bag ∪ (p.tree.names ∪ t.names)
    rw [names]
    ext x
    have lift : x ∈ p.tree.bag → x ∈ p.tree.names := fun h => p.tree.bag_subset_names h
    have into : x ∈ p.tree.names → x ∈ F := fun h => sub h
    simp only [mem_union,mem_sdiff]
    tauto
  have size : forks t ≤ U.card :=
    bound.trans (card_le_card (sdiff_subset.trans (names.symm.le.trans w.1)))
  change forks p.tree + forks t + 1 ≤ forks p.retained * (2 * U.card + 3) + (U.card+1)
  omega

end HasseJump.Frontier.Detour.Leaf.Direction
