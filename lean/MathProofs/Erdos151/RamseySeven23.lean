import MathProofs.Erdos151.RamseySpokes16
import MathProofs.Erdos151.RamseySixteen

/-! The slope 13 avoids every 17-vertex cut at order 23.
At degree six the only cuts below the line have 32 or 33 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace ActiveCuts.RowMasks.CutSearch

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}

theorem cut16_lower (h : Thin G S 6) (m : v ∈ S) (d : (neighborsIn G S v).card = 6)
    (n : (dual G S v).card = 16) : 68 ≤ mass G (dual G S v) := by
  have t := h.away m
  have := t.sixteen n
  obtain ⟨_,even⟩ := mass_even G (dual G S v)
  by_contra! small
  rcases (show mass G (dual G S v) = 64 ∨ mass G (dual G S v) = 66 by omega) with a|a
  · obtain ⟨g,i,f,r⟩ := known16_32 t n a
    have := r.spoke_bound h m (List.all_eq_true.mp spokes16_32 g i)
    omega
  obtain ⟨g,i,f,r⟩ := known16_33 t n a
  have := r.spoke_bound h m (List.all_eq_true.mp spokes16_33 g i)
  omega

def cutAt23 (q : ℕ) := if q = 16 then 34 else edgeFloor 5 q

theorem floor23 : Floor V 6 23 70 := by
  intro A T h n
  have low (x) (i : x ∈ T) :
      2 * cutAt23 (dual A T x).card ≤ mass A (dual A T x) := by
    unfold cutAt23
    split
    next q =>
      have := dual_size (G := A) i
      exact cut16_lower h i (by omega) q
    exact (edge_bounds 5 (by decide) (h.away i)).2
  exact h.raise_floor (e := 70) n cutAt23 low 13 61 (by decide) (by decide) (by decide +kernel)

end ActiveCuts.RowMasks.CutSearch

theorem ramsey_seven23 {V : Type*} [Fintype V] (S : Finset V) : RamseyOn S 23 7 :=
  ActiveCuts.ramsey_of_floor (ActiveCuts.RowMasks.CutSearch.floor23 (V := V)) (by decide) S

end Erdos151
