import MathProofs.HasseJump.BagLeafWeaveRoute
import MathProofs.HasseJump.BagGuideOrder

/-! # Deterministic choices among outgoing records -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n : ℕ} {s t : Target n} {u : Target n × Area n}

def namesKey (U : Area n) := (U.image Fin.val).sort (· ≤ ·)

theorem names_inj : Function.Injective (@namesKey n) := by
  intro x y h
  have eq := congrArg List.toFinset h
  simp only [namesKey,sort_toFinset] at eq
  exact Finset.image_injective Fin.val_injective eq

def word : Target n → List (List ℕ)
  | .tip C i => [0 :: i :: namesKey C]
  | .fork C i a b => (1 :: i :: namesKey C) :: (word a ++ word b)

theorem word_prefix {x y : List (List ℕ)} :
    word s ++ x = word t ++ y → s = t ∧ x = y := by
  induction s generalizing t x y with
  | tip C i =>
    cases t with
    | tip D j =>
      simp only [word,List.cons_append,List.nil_append,List.cons.injEq]
      rintro ⟨⟨_,rfl,h⟩,rfl⟩
      rw [names_inj h]
      exact ⟨rfl,rfl⟩
    | fork => simp [word]
  | fork C i l r il ir =>
    cases t with
    | tip => simp [word]
    | fork D j a b =>
      simp only [word,List.cons_append,List.append_assoc,List.cons.injEq]
      rintro ⟨⟨_,rfl,h⟩,k⟩
      obtain ⟨rfl,p⟩ := il k
      obtain ⟨rfl,rfl⟩ := ir p
      rw [names_inj h]
      exact ⟨rfl,rfl⟩

def offerKey (u : Target n × Area n) := namesKey u.2 :: word u.1

theorem key_inj : Function.Injective (@offerKey n) := by
  intro a b h
  obtain ⟨r,e⟩ := List.cons.inj h
  exact Prod.ext (word_prefix (x := []) (y := []) (congrArg (· ++ []) e)).1 (names_inj r)

def ordered (F : Finset (Target n × Area n)) :=
  letI := LinearOrder.lift' offerKey (@key_inj n)
  F.sort (· ≤ ·)

theorem mem_ordered {F : Finset (Target n × Area n)} : u ∈ ordered F ↔ u ∈ F := by
  let := LinearOrder.lift' offerKey (@key_inj n)
  exact mem_sort (· ≤ ·)

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
