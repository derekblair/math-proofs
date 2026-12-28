import MathProofs.Erdos151.RamseyCover65
import MathProofs.Erdos151.RamseyTight83

/-! At order 25 the improvement needs seven deleted neighbors.
At order 27 the improvement holds without any extension hypothesis. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Next

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V} {v : V}

theorem Thin.cut25_at_seven (h : Thin A S 8) (i : v ∈ S)
    (q : (dual A S v).card = 25) (d : 7 ≤ (neighborsIn A S v).card) :
    132 ≤ mass A (dual A S v) := by
  have low := (active_inputs (V := V)).at25 (h.away i) q
  obtain ⟨_,even⟩ := mass_even A (dual A S v)
  by_contra! small
  obtain ⟨g,u,f,r⟩ := window65 (h.away i) q (by omega)
  change ActiveCuts.RowMasks.spokeCheck 7 7 g = true at u
  exact (not_lt_of_ge d) (r.spoke_bound h i u)

theorem Order83.line14 (h : Thin A S 7) (n : S.card = 27) (m : mass A S = 166)
    (i : v ∈ S) :
    14*(neighborsIn A S v).card + 80 ≤
      mass A (dual A S v) + 2*((neighborsIn A S v).card * (neighborsIn A S v).card) := by
  have line := Order83.steep h n m i
  by_cases d : (neighborsIn A S v).card = 7
  · have low := Order83.at_seven h n m i d
    have ne : mass A (dual A S v) ≠ 78 := seven_rows h n (by omega) i d
    obtain ⟨_,even⟩ := mass_even A (dual A S v)
    rw [d]
    omega
  have := h.deg i
  omega

theorem Thin.floor84 (h : Thin A S 7) (n : S.card = 27) : 168 ≤ mass A S := by
  have low := (active_inputs (V := V)).at27 h n
  obtain ⟨_,even⟩ := mass_even A S
  by_contra! small
  have eq : mass A S = 166 := by omega
  have t := h.line_bound (a := 14) (b := 80) fun _ i => Order83.line14 h n eq i
  rw [n,eq] at t
  omega

end Erdos151
