import MathProofs.Erdos151.RamseySix75
import MathProofs.Erdos151.RamseyCover66

/-! At most 117 edges on 33 vertices would allow just 44 entries
in the seven rows over a 66-edge cut. The recheck gives a supporting
line at 116 and a stronger cut bound at 117. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Wide

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V} {v : V}

theorem Thin.seven67_small (h : Thin A S 8) (m : mass A S ≤ 234)
    (i : v ∈ S) (q : (dual A S v).card = 25) (d : (neighborsIn A S v).card = 7) :
    134 ≤ mass A (dual A S v) := by
  have low := h.cut25_at_seven i q d.ge
  obtain ⟨_,even⟩ := mass_even A (dual A S v)
  by_contra! small
  obtain ⟨g,u,f,r⟩ := window66 (h.away i) q (by omega)
  rcases u with early|⟨_,price⟩
  · exact (not_lt_of_ge d.ge) (r.spoke_bound h i early)
  exact price.exclude h i r d (by omega)

set_option maxHeartbeats 600000 in
theorem Thin.line116 (h : Thin A S 8) (n : S.card = 33) (m : mass A S ≤ 232)
    (i : v ∈ S) :
    8*(neighborsIn A S v).card + 176 ≤
      mass A (dual A S v) + 2*((neighborsIn A S v).card * (neighborsIn A S v).card) := by
  have top := (h.away i).excludes ((active_inputs (V := V)).eight29 _)
  have size := dual_size (G := A) i
  have hi := h.deg i
  rcases (show (neighborsIn A S v).card = 4 ∨ (neighborsIn A S v).card = 5 ∨
      (neighborsIn A S v).card = 6 ∨ (neighborsIn A S v).card = 7 ∨
      (neighborsIn A S v).card = 8 by omega) with d|d|d|d|d
  · have := (active_inputs (V := V)).at28 (h.away i) (by omega)
    rw [d]
    omega
  · have := (h.away i).floor84 (by omega)
    rw [d]
    omega
  · have := h.six76 i (by omega) (by omega)
    rw [d]
    omega
  · have := h.seven67_small (by omega) i (by omega) d
    rw [d]
    omega
  have bound := DeepFloors.base_floor (h.away i)
  rw [show (dual A S v).card = 24 by omega,show DeepFloors.base 24 = 56 by decide] at bound
  rw [d]
  omega

theorem Thin.floor117 (h : Thin A S 8) (n : S.card = 33) : 234 ≤ mass A S := by
  obtain ⟨_,even⟩ := mass_even A S
  by_contra! small
  have line := h.line_bound (a := 8) (b := 176) fun _ i => h.line116 n (by omega) i
  rw [n] at line
  omega

end Erdos151
