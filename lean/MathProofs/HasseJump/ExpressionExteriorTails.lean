import MathProofs.HasseJump.ExpressionExteriorEquivalence
import MathProofs.HasseJump.ExpressionSaturateTail
import MathProofs.HasseJump.FlatPalette

/-! # The previous explicit-directory obstruction has a small interval guide

The same polynomially generated list works for both modes and all tail
lengths. At the least palette its number of slots is quadratic.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax
open Saturated.Pentagon (tail Segment start_order edge_iff three)
open Profiles (target width)

def natural (p : Poset) := intervals p.code.N (List.range p.code.N)

theorem pts_natural {M : CostModel} : PTS M natural := by
  have n : PTS M fun p : Poset => p.code.N := pts_posetCode.comp pts_N
  exact pts_intervals n (PTS.range' n)

theorem quadratic (p : Poset) (k : ℕ) :
    (slots (natural p) k).length = (p.code.N+1)^2 * volume k := by
  rw [slot_count,natural,interval_count,List.length_range,volume]

private theorem segment {N : ℕ} (j : ℕ) (le : j+5 ≤ N) :
    ∃ t : Term (Fin N) (Fin 3), Segment (j+5) t ∧ Coded.leaves (named t) = List.range (j+5) := by
  induction j with
  | zero => exact start_order le
  | succ j ih =>
    obtain ⟨t,h,e⟩ := ih (by omega)
    obtain ⟨v,ok,eq⟩ := h.step_order (by omega) (by omega)
    rw [show j.succ+5 = j+5+1 by omega]
    exact ⟨v,ok,by rw [eq,e]; exact List.range_succ.symm⟩

theorem tails (d : Bool) (j : ℕ) : AdmitsOn d (tail j) (natural (tail j)) 3 := by
  obtain ⟨t,h,e⟩ := segment j le_rfl
  have full (x) := (h.mem x).mpr x.isLt
  have a : t.Presents true (Covers (tail j).code.rel) :=
    ⟨h.valid,full,fun x y => (h.graph x (full x) y (full y)).trans (edge_iff j x y).symm⟩
  have pres : t.Presents d (target d (tail j)) := by
    cases d
    · exact Flat.forget a
    · exact a
  have hit := own_order (p := tail j) pres
  erw [e] at hit
  exact hit

def Tails (p : Poset) := ∃ j, p = tail j

theorem tail_search (M : CostModel) (d : Bool) : Tapes M d Tails id := by
  apply Guides.tapes
  refine ⟨natural,(fast_input M d Tails).post pts_natural,?_⟩
  rintro _ ⟨j,rfl⟩
  rw [three]
  exact tails d j

theorem separation (d : Bool) :
    Tapes treeModel d Tails id ∧ ¬ Saturated.Local.Writer treeModel d Tails :=
  ⟨tail_search treeModel d,Saturated.Pentagon.obstruction d⟩

end HasseJump.Clique.Search.Exterior
