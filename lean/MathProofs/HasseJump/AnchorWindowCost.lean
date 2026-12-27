import MathProofs.HasseJump.AnchorWindow
import MathProofs.HasseJump.AnchorFour

/-! # Polynomial time and size for the full list of requests

The zero threshold in the original batch gives only dummy tags.
Preserve this convention even though the new interval supplies
enough primes at zero too.
-/

namespace HasseJump.AnchorOrder.Batch
open HasseTreedepth Param

def limit (x : Batch) := if x.2.1 = 0 then 0 else ceiling x.1 x.2.1

theorem calls_window (x : Batch) :
    calls x = emit x (scan x.2.1 (limit x)) := by
  by_cases h : x.2.1 = 0
  · simp only [calls,limit,if_pos h,h,mul_zero]
  rw [limit,if_neg h]
  unfold calls emit
  apply List.map_congr_left
  intro i hi
  exact congrArg (line x) (selected_ceiling (Nat.pos_of_ne_zero h)
    (⟨i,List.mem_range.mp hi⟩ : Fin x.1))

variable {M : CostModel}

theorem pts_limit : PTS M limit := by
  have k : PTS M fun x : Batch => x.1 := PTS.fst
  have d : PTS M fun x : Batch => x.2.1 := PTS.snd.fst'
  have b := d.add ((PTS.const 24).mul k)
  exact PTS.ite (PTS.beq d (PTS.const 0)) (PTS.const 0)
    (((PTS.const 32).mul (b.add (PTS.const 1))).pow 4)

theorem pts_calls : PTS M calls := by
  have d : PTS M fun x : Batch => x.2.1 := PTS.snd.fst'
  have ps := (d.pair pts_limit).comp pts_scan
  exact ((PTS.ident.pair ps).comp pts_emit).of_eq calls_window

theorem pts_requests : PTS M requests := by
  refine (pts_calls (M := M)).recode fun x => ?_
  simp only [enc_list,requests,calls,emit,List.map_map]
  rfl

end HasseJump.AnchorOrder.Batch
