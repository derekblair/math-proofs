import MathProofs.Erdos151.RamseyExact22
import MathProofs.Erdos151.RamseySeven23

/-! The 60-edge example at order 22 is sharp and unique up to layout.
It cannot be the remainder of a degree-five deletion at cap seven. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v w : V}

namespace ActiveCuts.RowMasks.CutSearch

set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem tight15_spokes : spokeCheck 5 6 tight15 = true := by decide +kernel
theorem tight22_spokes : spokeCheck 6 5 tight22 = true := by decide +kernel

private theorem cover22 {e : ℕ} {gs : Family} (score : (22-10)*(2*e) < 22*66)
    (cuts : checkCuts 5 22 e 10 66 (edgeFloor 5) [(5,31),(5,32),(6,25),(6,26)] = true)
    (five : Branch V 6 22 e 5 32 gs) (six : Branch V 6 22 e 6 26 gs) :
    Known V 6 22 e gs := by
  refine assemble (k := 5) 10 66 [(5,31),(5,32),(6,25),(6,26)] (by decide) score cuts ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · intro A T h n _ x m d c
    have := dual_size (G := A) m
    have low := (h.away m).sixteen (by omega)
    omega
  · exact five
  · intro A T h n _ x m d c
    have := dual_size (G := A) m
    obtain ⟨f,r⟩ := layout15 (h.away m) (by omega) c
    have := r.spoke_bound h m tight15_spokes
    omega
  exact six

theorem no22_59 : Known V 6 22 59 [] :=
  cover22 (by decide) (by decide +kernel) branch22_59_16_32 branch22_59_15_26

theorem covered22_60 : Known V 6 22 60 [tight22] :=
  cover22 (by decide) (by decide +kernel) branch22_60_16_32 branch22_60_15_26

def cutAt22 (q : ℕ) := if q = 16 then 32 else edgeFloor 5 q

theorem floor22 : Floor V 6 22 60 := by
  intro A T h n
  have low (x) (i : x ∈ T) :
      2 * cutAt22 (dual A T x).card ≤ mass A (dual A T x) := by
    unfold cutAt22
    split
    next q => exact (h.away i).sixteen q
    exact (edge_bounds 5 (by decide) (h.away i)).2
  have lower := h.raise_floor (e := 59) n cutAt22 low 8 74 (by decide) (by decide)
    (by decide +kernel)
  obtain ⟨_,even⟩ := mass_even A T
  by_contra! small
  obtain ⟨g,i,_⟩ := no22_59 h n (by omega)
  exact List.not_mem_nil i

end ActiveCuts.RowMasks.CutSearch

open ActiveCuts.RowMasks.CutSearch

theorem Thin.cut22_at_five (h : Thin G S 7) (m : v ∈ S)
    (n : (dual G S v).card = 22) (d : 5 ≤ (neighborsIn G S v).card) :
    122 ≤ mass G (dual G S v) := by
  have low := floor22 (h.away m) n
  obtain ⟨_,even⟩ := mass_even G (dual G S v)
  by_contra! small
  obtain ⟨g,i,f,r⟩ := covered22_60 (h.away m) n (by omega)
  obtain rfl := List.mem_singleton.mp i
  exact (not_lt_of_ge d) (r.spoke_bound h m tight22_spokes)

/-- Two nonadjacent vertices of degree five leave exactly 22 vertices.
Their closed neighborhoods are disjoint by the order-23 exclusion. -/
theorem Thin.pair_five_cut (h : Thin G S 8) (n : S.card = 34)
    (m : v ∈ S) (i : w ∈ dual G S v)
    (dv : (neighborsIn G S v).card = 5) (dw : (neighborsIn G S w).card = 5) :
    (dual G (dual G S v) w).card = 22 ∧ 122 ≤ mass G (dual G (dual G S v) w) := by
  have := ((h.away m).away i).excludes (ramsey_seven23 _)
  have b := degree_split i
  have c := dual_size (G := G) i
  have d := dual_size (G := G) m
  have size : (dual G (dual G S v) w).card = 22 := by omega
  exact ⟨size,(h.away m).cut22_at_five i size (by omega)⟩

end Erdos151
