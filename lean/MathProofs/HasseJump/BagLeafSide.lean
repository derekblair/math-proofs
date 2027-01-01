import MathProofs.HasseJump.BagLeafMessage
import MathProofs.HasseJump.BagLeafTrace

/-! # Directional tests at the edge to a child

The piece test is a Boolean query. No table of subsets is required by
the transition. A child sends the least possible union containing its
forced names and closed off the parent. If any union works, this one
works and can only reduce the overlap with the other child.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k i : ℕ} {G : Fin n → Fin n → Bool} {U A B C P D F : Area n}
  {s : Target n} {L : Rows n}

abbrev Query (n : ℕ) := Area n → Area n → Bool

def Correct (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) (q : Query n) :=
  ∀ B F, q B F = true ↔ (B,F) ∈ hidden G U k

def ask (H : Rows n) : Query n := fun B F => decide ((B,F) ∈ H)

theorem ask_correct : Correct G U k (ask (hidden G U k)) := by
  intro B F
  simp only [ask,decide_eq_true_eq]

variable {q : Query n}

def extendible (q : Query n) (A B D F : Area n) :=
  decide (D ⊆ F ∧ F ∩ A ⊆ D ∧ q B (B ∪ (F \ D)) = true)

theorem extendible_iff (h : Correct G U k q) :
    extendible q A B D F = true ↔ restores A (hidden G U k) B D F = true := by
  simp only [extendible,restores,decide_eq_true_eq,h B]

def key (G : Fin n → Fin n → Bool) (U : Area n) (s : Target n) (B : Area n) : Row n :=
  (B,forced G U B s.boundary)

/-- Restore just the component union forced by the edge to P. -/
def side (G : Fin n → Fin n → Bool) (U A : Area n) (q : Query n) (P : Area n) (L : Rows n) :
    Rows n :=
  (L.filter fun v => extendible q A v.1 v.2 (toward G U P v.2) = true ∧
    allows G U P (v.1,toward G U P v.2) = true).image fun v => (v.1,toward G U P v.2)

theorem side_sound (sym : ∀ x y, G x y = G y x) (h : Correct G U k q)
    (sub : L ⊆ messages G U A k s) {v : Row n} (m : v ∈ side G U A q P L) :
    v ∈ targetRows G U A k s ∧ allows G U P v = true := by
  obtain ⟨⟨B,D⟩,f,rfl⟩ := mem_image.mp m
  obtain ⟨a,t,e⟩ := mem_filter.mp f
  exact ⟨restore_target sym ((mem_messages sym).mp (sub a)).1 ((extendible_iff h).mp t),e⟩

theorem side_complete (sym : ∀ x y, G x y = G y x) (h : Correct G U k q)
    {v : Row n} (m : v ∈ targetRows G U A k s)
    (kept : key G U s v.1 ∈ L) (ok : allows G U P v = true) :
    ∃ w ∈ side G U A q P L, w.2 ⊆ v.2 ∧ allows G U P w = true := by
  rcases v with ⟨B,F⟩
  obtain ⟨D,msg,restore,pass,sub⟩ := (child_messages sym).mp ⟨F,m,ok,subset_rfl⟩
  rw [((mem_messages sym).mp msg).2] at restore pass sub
  exact ⟨_,mem_image.mpr ⟨_,mem_filter.mpr
    ⟨kept,(extendible_iff h).mpr restore,pass⟩,rfl⟩,sub,pass⟩

/-- Enumerate just private lists of length at most k+1. -/
def offers (U A : Area n) (k : ℕ) (C : Area n) (i : ℕ) :=
  ((Select.localSets (U \ A) (k+1)).image fun W => W ∪ C).filter fun B =>
    B ⊆ U ∧ B ∩ A = C ∧ (B \ A).card ≤ i ∧ B.card ≤ k+1

theorem offers_eq : offers U A k C i = choices U A k C i := by
  ext B
  simp only [offers,choices,mem_filter,mem_powerset]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  refine mem_image.mpr ⟨B \ A,Select.local_mem (sdiff_subset_sdiff h.1 subset_rfl)
    ((card_le_card sdiff_subset).trans h.2.2.2),?_⟩
  rw [← h.2.1]
  ext x
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

end HasseJump.Frontier.Detour.Leaf.Direction
