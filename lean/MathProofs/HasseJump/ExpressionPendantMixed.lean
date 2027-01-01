import MathProofs.HasseJump.ExpressionPendantGuide
import MathProofs.HasseJump.ExpressionCoreGridExactParts

/-! # Combining the path search with the earlier component algorithms

On a surviving profile quotient retain all the intervals of the earlier
candidate alongside the supports from the leaf scan. Different parts
may meet different promises. The algorithm never receives this choice.
-/

namespace HasseJump.Clique.Search.Pendant
open HasseTreedepth Param Slots.Syntax
open Profiles (width quotient)
open Parts (part)
open Exterior (Fast Tapes Orders fast_input)
open Cores (natural natural_time guide guide_ok orderOf append_fast restore_fits
  restore_fast restrict_fast from_parts connected)
open Cores.Traces (automatic pts_automatic screen enhanced enhanced_time enhanced_spec)
open Cores.Traces.Grid (Light widen_time widen_sound widen_miss)
open Probe.Table (build build_time build_spec build_le)

variable (d : Bool) (e l : ℕ)

def augmented (p : Poset) :=
  guide p (enhanced d e natural (Cores.Traces.automatic l) p) ++ directory p (cap d p)

def candidate := build d (augmented d e l)

theorem candidate_time (M : CostModel) :
    Fast M d (fun _ => True) (candidate d e l) := by
  have gen := enhanced_time d e natural (Cores.Traces.automatic l) (natural_time d M)
    ((fast_input M d (fun _ => True)).post (pts_automatic l))
  have read : PTS M orderOf := PTS.snd.snd'.comp Exterior.pts_leaves
  exact build_time (D := augmented d e l)
    (append_fast d (gen.post read).intervals (directory_time M d))

theorem candidate_spec (p : Poset) :
    width d p ≤ (candidate d e l p).1 ∧
    (candidate d e l p).1 ≤ (enhanced d e natural (Cores.Traces.automatic l) p).1 ∧
    LocalSupports.PresentsAt d p (candidate d e l p) (candidate d e l p).1 := by
  obtain ⟨lo,_,_,t,pres,_,eq,_⟩ := build_spec d (augmented d e l) p
  obtain ⟨u,g,ok⟩ := guide_ok (enhanced_spec d e natural (Cores.Traces.automatic l) p).2.2
  refine ⟨lo,build_le (D := augmented d e l) ?_,t,pres,eq⟩
  exact ⟨u,g.mono (fun _ a => List.mem_append_left _ a),ok⟩

theorem candidate_exact {p : Poset} (h : Promise d p) :
    (candidate d e l p).1 = width d p := by
  obtain ⟨u,pref,small,t,pres,g⟩ := h
  have fee := (Nat.pow_le_pow_right (by decide : 0 < 2) small).trans (cap_bound d p)
  refine le_antisymm (build_le (D := augmented d e l) ?_) (candidate_spec d e l p).1
  exact ⟨t,g.mono (fun _ a => List.mem_append_right _ (listed pref fee a)),pres⟩

variable (j a : ℕ)

def Mixed (p : Poset) :=
  ∀ i < p.code.N, let q := part p i
    (screen d e natural (Cores.Traces.automatic l) q).1 = false →
    (screen d e natural (Cores.Traces.automatic l) (quotient q)).1 = false →
      Promise d (quotient q) ∨ Light d j a (quotient q) ∨
      (enhanced d e natural (Cores.Traces.automatic l) (quotient q)).1 ≤ width d p

theorem mixed_exact (M : CostModel) :
    Tapes M d (Mixed d e l j a) id ∧ Orders M d (Mixed d e l j a) id := by
  have cost := restore_fast (widen_time d e l j a M)
    (restrict_fast (candidate_time d e l M) (fun _ _ => trivial))
  have result : Tapes M d (Mixed d e l j a) id := by
    refine from_parts (restrict_fast cost ?_) ?_
    · rintro _ ⟨p,_,i,hi,rfl⟩
      exact ⟨p,trivial,i,hi,rfl⟩
    intro p good i hi
    have le := Parts.width_part p i d
    apply restore_fits (widen_sound d e l j a) _ le
    intro miss skip
    obtain ⟨old,_⟩ := widen_miss d e l j a miss
    obtain ⟨core,big⟩ := widen_miss d e l j a skip
    obtain ⟨_,better,valid⟩ := candidate_spec d e l (quotient (part p i))
    refine ⟨_,?_,valid⟩
    rcases good i hi old core with path | light | fit
    · rw [candidate_exact d e l path,Profiles.width_eq]
      exact le
    · exact (big.not_ge (light.few (connected p i))).elim
    · exact better.trans fit
  exact ⟨result,result.orders⟩

end HasseJump.Clique.Search.Pendant
