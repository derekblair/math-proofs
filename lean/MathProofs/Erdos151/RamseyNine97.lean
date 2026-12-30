import MathProofs.Erdos151.RamseyPair97

/-! A counterexample to the floor at order 25 must realize 19/38.
For minimum degree at least five the exceptional search can be
restricted to nine tables, under the price hypothesis. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem find38 (h : Thin G S 7) (n : S.card = 25) (budget : mass G S ≤ 128) :
    ∃ v ∈ S, (neighborsIn G S v).card = 5 ∧ mass G (dual G S v) = 76 := by
  have table : checkCuts 6 25 64 6 98 FloorCascade.six [(4,44),(5,37),(5,38),(6,30)] = true :=
    by decide +kernel
  by_contra absent
  have line : S.card * 98 ≤ (S.card - 6) * mass G S := by
    apply h.line_bound
    intro v i
    by_contra! lt
    have := h.mass_split i
    have := dual_size (G := G) i
    obtain ⟨c,eq⟩ := mass_even G (dual G S v)
    have order : 25 - ((neighborsIn G S v).card + 1) = (dual G S v).card := by omega
    have cut := checkCuts_mem table (h.deg i) (c := c) (by omega)
    rw [order] at cut
    have ub := (h.away i).outside (empty_subset _)
    simp only [card_empty,zero_mul,add_zero,sum_empty] at ub
    have low := FloorCascade.atSix tight_six_floors (h.away i)
    have chosen := cut (edge_bounds 6 (by decide) (h.away i)).1 (by omega) (by omega) (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at chosen
    rcases chosen with ⟨d,rfl⟩|⟨d,rfl⟩|⟨d,rfl⟩|⟨d,rfl⟩
    · exact block25_20_44.exclude covered20_44 h i d (by omega) eq budget
    · exact block25_19_37.exclude covered19_37 h i d (by omega) eq budget
    · exact absent ⟨v,i,d,eq⟩
    exact (Blocked.cons Slope97.blocked Blocked.nil).exclude
      Slope97.single h i d (by omega) eq budget
  rw [n] at line
  omega

theorem floor_of_nine (test : priced19) (last : Blocked nine 6 5 21)
    (h : Thin G S 7) (n : S.card = 25) (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card) :
    130 ≤ mass G S := by
  by_contra! small
  obtain ⟨_,even⟩ := mass_even G S
  have budget : mass G S ≤ 128 := by omega
  obtain ⟨v,i,d,cut⟩ := find38 h n budget
  obtain ⟨g,u,f,r,_⟩ := paired test h n budget min i d cut
  obtain ⟨grow,empty⟩ := last g u
  obtain ⟨xs,mem⟩ := budget_survivor h i r d (t := 21) (by omega) grow
  rw [empty] at mem
  exact List.not_mem_nil mem

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97
