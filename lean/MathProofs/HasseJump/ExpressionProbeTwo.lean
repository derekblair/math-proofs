import MathProofs.HasseJump.ExpressionProbeGuides
import MathProofs.HasseJump.ExpressionProbeGap
import MathProofs.HasseJump.ExpressionTwoCost

/-! # One bounded synthesis algorithm exact through two colours

Use the leaf intervals of the polynomial small-palette construction
as the second guide. It need not pass its reserve test. On failure its
sweep still supplies another upper bound for the combined search.
-/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Slots.Syntax Exterior
open Profiles (width)
open Exterior.Matching (diagram)

def extra (d : Bool) (p : Poset) :=
  intervals p.code.N (Coded.leaves (Two.discover 4 0 d p).2.2)

def improved (d : Bool) := build d (extra d)

theorem improved_time (M : CostModel) (d : Bool) :
    Fast M d (fun _ => True) (improved d) := by
  have leaves : PTS M fun s : Source => Coded.leaves s.2.2 := PTS.snd.snd'.comp pts_leaves
  have aux := (fast_input M d (fun _ => True)).post ((Two.pts_discover 4 0 d).comp leaves)
  exact build_time (D := extra d) aux.intervals

theorem extra_admits (d : Bool) (p : Poset) :
    AdmitsOn d p (extra d p) (Two.discover 4 0 d p).1 := by
  obtain ⟨k,t,pres,eq⟩ := Two.discover_spec 4 0 d p
  rw [extra,eq]
  exact own_order (p := p) pres

theorem improved_bounds (d : Bool) (p : Poset) :
    width d p ≤ (improved d p).1 ∧ (improved d p).1 ≤
      min (Probe.budget d (width false p)) (Two.discover 4 0 d p).1 := by
  have h := build_spec d (extra d) p
  exact ⟨h.1,le_min h.2.1 (build_le (D := extra d) (extra_admits d p))⟩

theorem improved_exact (d : Bool) (p : Poset)
    (h : width d p ≤ 2 ∨ Two.test 4 0 p = true ∨ Band.band p ≤ 1) :
    (improved d p).1 = width d p := by
  obtain ⟨lo,bounds⟩ := improved_bounds d p
  have hi := bounds.trans (min_le_right _ _)
  refine le_antisymm ?_ lo
  rcases h with small | pass | short
  · have eq := Two.truncated 4 0 d p le_rfl
    omega
  · exact hi.trans_eq (Two.exact_of_test 4 0 d p pass)
  · exact hi.trans_eq (Two.exact_of_band 4 0 d p le_rfl short)

theorem repaired (d : Bool) :
    (improved d (diagram 2)).1 = 2 ∧
    winner d (ordered (diagram 2) (permutation (diagram 2))) = 3 := by
  obtain ⟨lo,hi⟩ := gap d
  exact ⟨(improved_exact d _ (.inl lo.le)).trans lo,hi⟩

end HasseJump.Clique.Search.Probe.Table
