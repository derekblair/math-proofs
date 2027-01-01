import MathProofs.Erdos151.RamseyReduce97
import MathProofs.Erdos151.RamseyActiveFloors

/-! Separate the coverage of 25/67 from the two finite row tests.
The lower bound at 129 is explicit, so no large block root is needed
to check the reduction. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97

def other (g : List ℕ) : Bool :=
  [54,55,56].all fun t => decide (completions g 7 8 t = [])

def listed (c : List ℕ × List (List ℕ)) : Bool :=
  (Pairs c.1).all fun xs => decide (xs ∈ c.2 ∨ (c.1 = graph2 ∧ xs = rejected))

theorem covered_of_listed {c : List ℕ × List (List ℕ)} (mem : c ∈ catalogue)
    (ok : listed c = true) : Covered c.1 :=
  ⟨c,mem,rfl,fun xs i => of_decide_eq_true (List.all_eq_true.mp ok xs i)⟩

noncomputable section
open Finset
open scoped Classical

theorem absent {g : List ℕ} {f : ℕ → Fin 34} {G : SimpleGraph (Fin 34)}
    {v : Fin 34} (h : Thin G univ 8) (r : Layout G (dual G univ v) g f)
    (small : 258 ≤ mass G univ) (deg : (neighborsIn G univ v).card = 8)
    (cut : mass G (dual G univ v) = 134) (ok : other g = true) : False := by
  have := h.rowsum_le v
  have := h.mass_split (mem_univ v)
  let t := rowsum G univ v - 8
  have mem : t ∈ [54,55,56] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold t
    omega
  have budget : mass G univ = mass G (dual G univ v) + 2*(8+t) := by
    unfold t
    omega
  obtain ⟨ws,bits,_,_,_,entry⟩ := complete h (mem_univ v) r deg budget
  have empty : completions g 7 8 t = [] := of_decide_eq_true (List.all_eq_true.mp ok t mem)
  rw [empty] at entry
  exact List.not_mem_nil entry

theorem cover_of_tests {outside : Family}
    (floor : Floor (Fin 34) 8 34 129)
    (known : Known (Fin 34) 7 25 67 (outside ++ catalogue.map Prod.fst))
    (negative : outside.all other = true)
    (positive : catalogue.all listed = true) : Cover67 := by
  intro lo hi X r v deg cut
  have h := r.thin34
  have size := dual_size (G := r.graph) (mem_univ v)
  rw [card_univ,Fintype.card_fin] at size
  obtain ⟨g,i,f,layout⟩ := known (h.away (mem_univ v)) (by omega) cut
  rcases List.mem_append.mp i with before|after
  · exact (absent h layout (floor h (by simp)) deg cut
      (List.all_eq_true.mp negative g before)).elim
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp after
  exact ⟨_,_,layout,covered_of_listed m (List.all_eq_true.mp positive _ m)⟩

end
end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97
