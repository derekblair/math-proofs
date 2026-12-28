import MathProofs.HasseJump.ExpressionCutTime
import MathProofs.HasseJump.ExpressionTwoCost

/-! # Compress before computing the cut bounds

The ordinary minimum is invariant under cloning and takes a maximum
over components. Neither property is assumed for separated expressions.
Intersect the resulting interval with the polynomial test through two.
-/

namespace HasseJump.Clique.Search.Cuts.Local
open HasseTreedepth Param
open Profiles (quotient width)
open Parts (part Index)

def span (xs : List (ℕ × ℕ)) :=
  (maxList (1 :: xs.map Prod.fst),maxList (1 :: xs.map Prod.snd))

def restrict (s : ℕ × ℕ) (a : ℕ) := (max s.1 (min 3 a),min s.2 a)

variable (d : Bool)

def call (q : Index) := Numeric.endpoints d (quotient (part q.1 q.2))

variable (p : Poset)

def coarse := span ((List.range p.code.N).map fun i => call d (p,i))

def bounds := restrict (coarse d p) (Two.discover 4 0 d p).1

theorem local_interval (i : ℕ) :
    (call d (p,i)).1 ≤ width d (part p i) ∧
    width d (part p i) ≤ (call d (p,i)).2 ∧
    (call d (p,i)).2 ≤ 2 * (call d (p,i)).1 := by
  have h := interval d (quotient (part p i))
  rw [Profiles.width_eq] at h
  exact h

theorem upper_le : (coarse d p).2 ≤ 2 * (coarse d p).1 := by
  have base : 1 ≤ (coarse d p).1 := le_maxList_of_mem List.mem_cons_self
  apply maxList_le
  intro j hj
  rcases List.mem_cons.mp hj with rfl | m
  · omega
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
  have le : z.1 ≤ (coarse d p).1 :=
    le_maxList_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩))
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  exact (local_interval d p i).2.2.trans (Nat.mul_le_mul_left _ le)

theorem contains : (coarse d p).1 ≤ width d p ∧ width d p ≤ (coarse d p).2 := by
  constructor
  · apply maxList_le
    intro j hj
    rcases List.mem_cons.mp hj with rfl | m
    · exact Parts.width_pos p d
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact (local_interval d p i).1.trans (Parts.width_part p i d)
  · rcases Parts.palette_mem d p with e | ⟨i,hi,e⟩
    · rw [e]
      exact le_maxList_of_mem List.mem_cons_self
    rw [← e]
    exact (local_interval d p i).2.1.trans (le_maxList_of_mem
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_map.mpr
        ⟨i,List.mem_range.mpr hi,rfl⟩,rfl⟩)))

theorem spec :
    (bounds d p).1 ≤ width d p ∧ width d p ≤ (bounds d p).2 ∧
      (bounds d p).2 ≤ 2 * (bounds d p).1 ∧
      min 3 (bounds d p).1 = min 3 (width d p) ∧
      min 3 (bounds d p).2 = min 3 (width d p) := by
  have h := Two.truncated 4 0 d p le_rfl
  have le : width d p ≤ (Two.discover 4 0 d p).1 := by
    obtain ⟨k,t,ok,eq⟩ := Two.discover_spec 4 0 d p
    rw [eq]
    exact ((Profiles.original_spec d p).2.1 k).mp ⟨t,ok⟩
  have a := upper_le d p
  obtain ⟨b,c⟩ := contains d p
  simp only [bounds,restrict]
  omega

theorem exact_small (small : width d p ≤ 2) :
    bounds d p = (width d p,width d p) := by
  obtain ⟨_,_,_,a,b⟩ := spec d p
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

end HasseJump.Clique.Search.Cuts.Local
