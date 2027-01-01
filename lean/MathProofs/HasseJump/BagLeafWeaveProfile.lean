import MathProofs.HasseJump.BagLeafWeaveCompare
import MathProofs.HasseJump.BagLeafConsume

/-! # Retaining exactly the paths to new boundary names -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n : ℕ} {S U W F : Area n} {g : GuideTree n} {s t : Target n}
  {f h : Area n → ℕ} {p q : Slot n}

def pruneAt (S W F : Area n) (s : Target n) : Slot n :=
  if F ∩ S ⊆ W then none else some s

def profile (S : Area n) (f : Area n → ℕ) : GuideTree n → Target n
  | .tip B => .tip (B ∩ S) (f B)
  | .fork B l r => expandAt (B ∩ S) (f B)
      (pruneAt S B l.names (profile S f l)) (pruneAt S B r.names (profile S f r))

def GoodTail (p : Slot n) :=
  ∀ t, p = some t → Padded t ∧ ∀ j, t ≠ .tip ∅ j

theorem profile_tip {C : Area n} {i : ℕ} (e : profile S f g = .tip C i) :
    g.names ∩ S = C := by
  cases g with
  | tip => cases e; rfl
  | fork B l r =>
    rw [profile] at e
    unfold pruneAt at e
    split at e <;> split at e <;> try contradiction
    rename_i a b
    cases e
    rw [GuideTree.names,union_inter_distrib_right,union_inter_distrib_right]
    exact union_eq_left.mpr (union_subset
      (subset_inter a inter_subset_right) (subset_inter b inter_subset_right))

theorem tail_ok (ok : Padded (profile S f g)) : GoodTail (pruneAt S W g.names (profile S f g)) := by
  intro t eq
  unfold pruneAt at eq
  split at eq
  · contradiction
  rename_i live
  cases eq
  exact ⟨ok,fun _ e => live (by rw [profile_tip e]; exact empty_subset _)⟩

theorem expand_padded (ok : GoodTail p) (other : GoodTail q) (C : Area n) (i : ℕ) :
    Padded (expandAt C i p q) := by
  cases p <;> cases q
  · trivial
  · exact ⟨(other _ rfl).1,trivial,by simp⟩
  · exact ⟨(ok _ rfl).1,trivial,by simp⟩
  exact ⟨(ok _ rfl).1,(other _ rfl).1,fun j e => ((other _ rfl).2 j e).elim⟩

theorem profile_padded (S : Area n) (f : Area n → ℕ) (g : GuideTree n) :
    Padded (profile S f g) := by
  induction g with
  | tip => trivial
  | fork _ _ _ il ir => exact expand_padded (tail_ok il) (tail_ok ir) _ _

inductive BelowSlot : Slot n → Slot n → Prop where
  | off : BelowSlot none none
  | on {s t : Target n} : Raises s t → BelowSlot (some s) (some t)

theorem expand_mono {a b : Slot n} {i j : ℕ} (C : Area n) (le : i ≤ j)
    (l : BelowSlot p a) (r : BelowSlot q b) :
    Raises (expandAt C i p q) (expandAt C j a b) := by
  cases l with
  | off =>
    cases r with
    | off => exact .tip le
    | on y => exact .fork le y (.refl _)
  | on x =>
    cases r with
    | off => exact .fork le x (.refl _)
    | on y => exact .fork le x y

theorem prune_mono (S W F : Area n) (e : Raises s t) :
    BelowSlot (pruneAt S W F s) (pruneAt S W F t) := by
  unfold pruneAt
  split
  · exact .off
  exact .on e

theorem profile_mono (S : Area n) (le : ∀ B ∈ g.bags, f B ≤ h B) :
    Raises (profile S f g) (profile S h g) := by
  induction g with
  | tip B => exact .tip (le B (mem_singleton_self _))
  | fork B l r il ir =>
    exact expand_mono _ (le B (mem_insert_self _ _))
      (prune_mono _ _ _ (il fun _ m => le _ (mem_insert_of_mem (mem_union_left _ m))))
      (prune_mono _ _ _ (ir fun _ m => le _ (mem_insert_of_mem (mem_union_right _ m))))

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
