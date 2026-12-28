import MathProofs.HasseJump.CountingEncodeEnds

/-! # Binary recovery and the entire list of replies in a single run -/

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param HasseJump.CountingEncode
open HasseJump.AnchorOrder (Batch fours countFour)

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

/-- The caller pays for producing the questions and for recovering the
final binary result from genuine replies. No counter is assumed here. -/
def WordCost : Prop :=
  ∃ (read : P.base.I × Batch.Mail → List ℕ) (t : P.base.I → ℕ) (u : P.base.I × Batch.Mail → ℕ),
    (∀ x, read (x,(r.ask x).map Batch.bits) = word (P.value x)) ∧
    M.Runs r.ask t ∧ M.Runs read u ∧
    FPTBound P.base fun x => t x + u (x,(r.ask x).map Batch.bits) +
      csize (r.ask x) + csize ((r.ask x).map Batch.bits) + csize (word (P.value x))

theorem word_cost (h : HasWidth M P.base P.value) : r.WordCost := by
  have result := word_size h
  obtain ⟨w,⟨v,width,hv⟩,small,le⟩ := h
  obtain ⟨t,u,ask,read,cost⟩ := r.binary_cost
  obtain ⟨a,first⟩ := M.fst (α := P.base.I) (β := Batch.Mail)
  obtain ⟨b,emit,hb⟩ := (write_time (M := M)).1
  have copy : FPTBound P.base (fun _ => a) := ⟨fun _ => a,0,fun _ => by simp⟩
  have extra := sum_time (sum_time copy hv) (writer_bound small le hb)
  obtain ⟨g,e,lim⟩ := sum_time (sum_time cost extra) result
  let finish := fun z : P.base.I × Batch.Mail => write (r.readBits z,w z.1)
  refine ⟨finish,t,_,?_,ask,M.comp (M.pair read (M.comp first width)) emit,g,e,fun x => ?_⟩
  · intro x
    unfold finish
    rw [r.readBits_eq]
    exact write_eq _ _ (le x)
  · apply le_trans _ (lim x)
    apply le_of_eq
    change t x + (u (x,(r.ask x).map Batch.bits) + (a + v x) +
      b (r.readBits (x,(r.ask x).map Batch.bits),w x)) + csize (r.ask x) +
      csize ((r.ask x).map Batch.bits) + csize (word (P.value x)) = _
    rw [r.readBits_eq]
    ac_rfl

/-- Save the source input and the binary mail once each. The final
result contains the very same mail that the recovery program reads. -/
def WordRun : Prop :=
  ∃ t, M.Runs (fun x => ((r.ask x).map Batch.bits,word (P.value x))) t ∧
    FPTBound P.base fun x => t x + csize (r.ask x) +
      csize ((r.ask x).map Batch.bits) + csize (word (P.value x))

theorem word_run (cost : r.WordCost) (h : FPTComputable M fours countFour) :
    r.WordRun := by
  obtain ⟨finish,t,u,correct,ask,read,lim⟩ := cost
  obtain ⟨v,reply,hv⟩ := r.tagged_time (answer := Batch.binaryAnswer)
    (Batch.counter_iff.mpr h)
  obtain ⟨a,save⟩ := M.ident (α := P.base.I)
  obtain ⟨b,keep⟩ := M.snd (α := P.base.I) (β := Batch.Mail)
  have copy : FPTBound P.base (fun _ => a+b) := ⟨fun _ => a+b,0,fun _ => by simp⟩
  obtain ⟨g,e,bound⟩ := sum_time (sum_time lim hv) copy
  have run := M.comp (M.pair save (M.comp ask reply)) (M.pair keep read)
  refine ⟨_,M.of_eq run ?_,g,e,fun x => ?_⟩
  · intro x
    exact congrArg (fun y => ((r.ask x).map Batch.bits,y)) (correct x).symm
  · apply le_trans _ (bound x)
    apply le_of_eq
    change a + (t x + v (r.ask x)) + (b + u (x,(r.ask x).map Batch.bits)) +
      csize (r.ask x) + csize ((r.ask x).map Batch.bits) + csize (word (P.value x)) = _
    ac_rfl

end HasseJump.WeightedCNF.JumpReduction
