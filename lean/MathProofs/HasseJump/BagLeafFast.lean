import MathProofs.HasseJump.BagLeafOracle
import MathProofs.HasseJump.BagLeafWitness

/-! # Catalogue and exact root projection using only small bags

The same directory serves every proposed target. For a request for
all roots alone, a single pass over the small bags suffices.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n} {s : Target n}

def profiles (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) :=
  let q := oracle G U k
  (Shape.shapes A).biUnion fun p =>
    ((proposals k p).filter fun t => solve G U A k q t ≠ ∅).image (Prod.mk p)

theorem profiles_eq (sym : ∀ x y, G x y = G y x) :
    profiles G U A k = catalogue G U A k := by
  simp only [profiles,catalogue,accepted,passes,decide_eq_true_eq,solve_eq sym (oracle_correct sym)]

theorem directional_witness (sym : ∀ x y, G x y = G y x) :
    B ∈ directional G U A k s ↔ ∃ p, witnessAt G U A k s B = some p := by
  rw [directional_eq sym,witnessAt_iff sym]

def allRoots (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) :=
  let q := oracle G U k
  (smallBags U k).filter fun B => q B U = true

theorem mem_allRoots (sym : ∀ x y, G x y = G y x) :
    B ∈ allRoots G U k ↔ (B,U) ∈ hidden G U k := by
  simp only [allRoots,mem_filter,mem_smallBags,oracle_correct sym B U]
  refine ⟨And.right,fun m => ⟨?_,m⟩⟩
  obtain ⟨a,_,c,_⟩ := (pieces_iff sym).mp m
  exact ⟨a,c⟩

theorem allRoots_eq (sym : ∀ x y, G x y = G y x) (sub : A ⊆ U) :
    allRoots G U k = outputBags G U A k := by
  ext W
  rw [mem_allRoots sym,outputBags_hidden sym sub]

theorem allRoots_width (sym : ∀ x y, G x y = G y x) :
    (allRoots G univ k).Nonempty ↔ TreewidthLE (fun x y => G x y = true) k := by
  rw [← leafTest_width (A := ∅) sym,leafTest_iff sym (empty_subset _)]
  constructor
  · rintro ⟨W,m⟩
    obtain ⟨t,l,a,c,s,_⟩ := (full_branch sym).mp ((mem_allRoots sym).mp m)
    exact ⟨t,l,a,c,s⟩
  rintro ⟨t,l,a,c,s⟩
  exact ⟨t.bag,(mem_allRoots sym).mpr ((full_branch sym).mpr ⟨t,l,a,c,s,rfl⟩)⟩

end HasseJump.Frontier.Detour.Leaf.Direction
