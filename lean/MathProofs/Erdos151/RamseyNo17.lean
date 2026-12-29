import MathProofs.Erdos151.RamseyWindow95
import MathProofs.Erdos151.RamseyPackFourteen

/-! The unique 13/15 table cannot take three independent rows of total
length six. This removes the 17/24 branch from the 25/68 search. -/
open Finset
namespace Erdos151.Window95
open ActiveCuts.RowMasks.CutSearch ActiveCuts.RowMasks.CutSearch.PackedCuts

set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
theorem empty17 : completions mask13_15_0 5 3 6 = [] := by
  have empty : candidates mask13_15_0 5 3 6 = [] := by decide +kernel
  simp [completions,empty]

noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

theorem floor17 (h : Thin G S 6) (n : S.card = 17) : 50 ≤ mass G S := by
  have lb := (edge_bounds 6 (by decide) h).2
  rw [n,show edgeFloor 6 17 = 24 by decide] at lb
  obtain ⟨_,even⟩ := mass_even G S
  by_contra! small
  obtain ⟨v,i,c,j,e,_⟩ := at24 h n (by omega)
  simp only [atMinimum,List.mem_singleton,Prod.mk.injEq] at j
  obtain ⟨degree,rfl⟩ := j
  have := dual_size (G := G) i
  obtain ⟨g,u,f,r⟩ := covered13_15 (h.away i) (by omega) e
  rw [family13_15,List.mem_singleton] at u
  subst g
  exact exclude_cut h i ⟨f,r⟩ empty17 degree (by omega)

def outer12 := outer.erase (7,24)

theorem at68_reduced (h : Thin G S 7) (n : S.card = 25) (m : mass G S = 136) :
    Window94.Minimum G S 10 outer12 := by
  obtain ⟨v,i,c,j,e,best⟩ := at68 h n m
  have ne : ((neighborsIn G S v).card,c) ≠ (7,24) := by
    intro eq
    rw [Prod.mk.injEq] at eq
    have := dual_size (G := G) i
    have := floor17 (h.away i) (by omega)
    omega
  exact ⟨v,i,c,(List.mem_erase_of_ne ne).2 j,e,best⟩

end
end Erdos151.Window95
