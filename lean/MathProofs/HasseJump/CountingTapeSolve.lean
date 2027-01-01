import MathProofs.HasseJump.CountingTapeRun

/-! # Running the same total caller under a position solver

Keep the Boolean tape as part of the result. Its entries come from
actual calls on the expanded rows, in occurrence order.
-/

namespace HasseJump.CountingPosition
open HasseTreedepth Param
open HasseJump.AnchorOrder (Batch countFour)

def strip (mail : Batch.Mail) : Tape :=
  mail.map fun z => z.2.map fun d => decide (d = 1)

theorem strip_time {M : CostModel} : PTS M strip := by
  have test : PTS M fun d : ℕ => decide (d = 1) := PTS.ident.eq' (PTS.const 1)
  have line : PTS M fun z : Batch.Tagged × List ℕ => z.2.map fun d => decide (d = 1) :=
    PTS.snd.comp (PTS.map' test)
  exact PTS.map' line

theorem strip_eq (rows : List Row) : strip (rows.map reply) = rows.map results := by
  rw [strip,List.map_map]
  apply List.map_congr_left
  intro z _
  change ((z.2.map fun p => digit 2 (countFour p.1) p.2).map fun d =>
    decide (d = 1)) = results z
  rw [List.map_map] <;> rfl

end HasseJump.CountingPosition

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param CountingEncode CountingPosition
open HasseJump.AnchorOrder (fours countFour)

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

theorem tape_size : FPTBound P.base (fun x => csize (tape (r.ask x))) := by
  obtain ⟨g,e,lim⟩ := CountingPosition.charge (B := P.base)
    (fun x => (r.bitRows x).map reply) (strip_time (M := M)).2 r.bit_reply_size
  refine ⟨g,e,fun x => ?_⟩
  have b := lim x
  dsimp only at b
  rw [strip_eq] at b
  exact b

theorem tape_replies (h : FPT M (problem fours countFour)) :
    ∃ v, M.Runs (fun rows : List Row => rows.map results) v ∧
      FPTBound P.base (fun x => v (r.bitRows x)) := by
  obtain ⟨_,answer,hv⟩ := r.position_replies h
  obtain ⟨_,project,p⟩ := (strip_time (M := M)).1
  have extra := CountingPosition.charge (B := P.base) (fun x => (r.bitRows x).map reply)
    p r.bit_reply_size
  exact ⟨_,M.of_eq (M.comp answer project) (fun rows => (strip_eq rows).symm),sum_time hv extra⟩

def TapeRun : Prop :=
  ∃ t, M.Runs (fun x => (tape (r.ask x),word (P.value x))) t ∧
    FPTBound P.base (fun x => t x + csize (r.ask x) + csize (r.bitRows x) +
      csize (tape (r.ask x)) + csize (word (P.value x)))

theorem tape_run (cost : r.TapeCost) (h : FPT M (problem fours countFour)) :
    r.TapeRun := by
  obtain ⟨read,t,u,correct,ask,decode,f,d,lim⟩ := cost
  obtain ⟨v,fillBits,hv⟩ := r.tape_replies h
  obtain ⟨a,save⟩ := M.ident (α := P.base.I)
  obtain ⟨b,keep⟩ := M.snd (α := P.base.I) (β := Tape)
  have copy : FPTBound P.base (fun _ => a+b) := ⟨fun _ => a+b,0,fun _ => by simp⟩
  have caller : FPTBound P.base (fun x => t x + u (x,tape (r.ask x)) +
      csize (r.ask x) + csize (r.bitRows x) + csize (read (x,tape (r.ask x)))) :=
    ⟨f,d,fun x => lim x (tape (r.ask x))⟩
  obtain ⟨g,e,bound⟩ := sum_time (sum_time (sum_time caller hv) copy) r.tape_size
  have run := M.comp (M.pair save (M.comp ask fillBits)) (M.pair keep decode)
  refine ⟨_,M.of_eq run ?_,g,e,fun x => ?_⟩
  · intro x
    exact congrArg (fun y => (tape (r.ask x),y)) (correct x).symm
  · apply le_trans _ (bound x)
    apply le_of_eq
    change a + (t x + v (r.bitRows x)) + (b + u (x,tape (r.ask x))) +
      csize (r.ask x) + csize (r.bitRows x) + csize (tape (r.ask x)) +
      csize (word (P.value x)) = _
    dsimp only
    rw [correct]
    ac_rfl

end HasseJump.WeightedCNF.JumpReduction
