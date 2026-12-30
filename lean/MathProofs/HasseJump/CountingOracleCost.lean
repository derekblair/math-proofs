import MathProofs.HasseJump.CountingOracle

/-! # Executing a nonadaptive reduction to exact jump counts

The question list and the total bit length of the numerical answers
have unconditional bounds. A counter is needed only to fill in the
answers. The recovery run is charged on this genuine transcript.
-/

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param
open HasseJump.AnchorOrder (Batch Four fours countFour)

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

theorem question_size : FPTBound P.base fun x => csize (r.ask x) := by
  obtain ⟨_,_,_,_,f,d,cost⟩ := r.cost
  exact ⟨f,d,fun x => (Nat.le_add_left _ _).trans (cost x)⟩

/-- Sum the binary lengths with multiplicity, including repeated queries. -/
theorem answer_bits :
    FPTBound P.base fun x => ((r.ask x).map fun q => (countFour q.2).size).sum := by
  obtain ⟨f,d,size⟩ := r.question_size
  refine ⟨fun k => r.bound k * (f k * f k + 1),d+d,fun x => ?_⟩
  let k := P.base.param x
  have single (q : Batch.Tagged) (hq : q ∈ r.ask x) :
      (countFour q.2).size ≤ (f k * f k + 1) * (P.base.size x + 1)^(d+d) := by
    have small : fours.size q.2 ≤ f k * (P.base.size x + 1)^d :=
      (Batch.target_le q).trans ((csize_le_of_mem hq).trans (size x))
    refine (Batch.answer_bits q.2).trans ?_
    rw [Nat.add_mul,Nat.one_mul]
    refine Nat.add_le_add ?_ (one_le_succ_pow _ _)
    refine (Nat.mul_le_mul small small).trans_eq ?_
    rw [pow_add]
    ac_rfl
  rw [Nat.mul_assoc (r.bound (P.base.param x))]
  exact (sum_map_le_of_mem (v := fun q : Batch.Tagged => (countFour q.2).size)
    single).trans (Nat.mul_le_mul_right _ (r.calls x))

/-- Bound the time of mapping a counter on the lists actually asked.
The reply can use any code. The parameter factor need not be monotone. -/
theorem tagged_time {A : Type} [Code A] {answer : Four → A}
    (h : FPTComputable M fours answer) :
    ∃ v, M.Runs (List.map fun q : Batch.Tagged => (q,answer q.2)) v ∧
      FPTBound P.base fun x => v (r.ask x) := by
  obtain ⟨f,d,size⟩ := r.question_size
  obtain ⟨u,run,g,e,cost⟩ := h
  obtain ⟨a,keep⟩ := M.ident (α := Batch.Tagged)
  obtain ⟨b,target⟩ := M.snd (α := ℕ) (β := Four)
  let time := fun q : Batch.Tagged => a + (b + u q.2)
  have step : M.Runs (fun q : Batch.Tagged => (q,answer q.2)) time :=
    M.pair keep (M.comp target run)
  obtain ⟨c,mapped⟩ := M.mapList step
  let factor := fun k => Param.sup g (2*((r.bound k)^2+1)) * (f k+1)^e
  let each := fun k => a+b+factor k
  refine ⟨_,mapped,fun k => c * (r.bound k * each k + r.bound k + 1),d*e,fun x => ?_⟩
  let k := P.base.param x
  let N := (P.base.size x+1)^(d*e)
  have pos : 1 ≤ N := one_le_succ_pow _ _
  have single (q : Batch.Tagged) (hq : q ∈ r.ask x) : time q ≤ each k * N := by
    have small := (Batch.target_le q).trans ((csize_le_of_mem hq).trans (size x))
    have t : u q.2 ≤ factor k * N :=
      (cost q.2).trans (query_bound g e (r.deletions x q hq) small)
    change a + (b + u q.2) ≤ (a+b+factor k) * N
    rw [← Nat.add_assoc,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ pos) t
  change c * (((r.ask x).map time).sum + (r.ask x).length + 1) ≤
    c * (r.bound k * each k + r.bound k + 1) * N
  rw [Nat.mul_assoc c,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc (r.bound k)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
    ((sum_map_le_of_mem (v := time) single).trans (Nat.mul_le_mul_right _ (r.calls x)))
    ((r.calls x).trans (Nat.le_mul_of_pos_right _ pos))) pos)

theorem reply_time (h : FPTComputable M fours countFour) :
    ∃ v, M.Runs (List.map Batch.answered) v ∧
      FPTBound P.base fun x => v (r.ask x) :=
  r.tagged_time (answer := countFour) h

theorem transcript (h : FPTComputable M fours countFour) :
    FPTComputable M P.base fun x => (r.ask x).map Batch.answered := by
  obtain ⟨t,_,make,_,f,d,cost⟩ := r.cost
  obtain ⟨_,reply,hv⟩ := r.reply_time h
  have ht : FPTBound P.base t := by
    refine ⟨f,d,fun x => ?_⟩
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (cost x))
  exact ⟨_,M.comp make reply,sum_time ht hv⟩

include r in
/-- Every reduction in this interface transfers fixed-parameter tractability. -/
theorem fpt (h : FPTComputable M fours countFour) :
    FPTComputable M P.base P.value := by
  obtain ⟨_,u,_,read,f,d,cost⟩ := r.cost
  obtain ⟨_,emit,ht⟩ := r.transcript h
  obtain ⟨a,save⟩ := M.ident (α := P.base.I)
  have copy : FPTBound P.base (fun _ => a) := ⟨fun _ => a,0,fun _ => by simp⟩
  have hu : FPTBound P.base (fun x => u (x,(r.ask x).map Batch.answered)) := by
    refine ⟨f,d,fun x => ?_⟩
    exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (cost x))
  exact ⟨_,M.of_eq (M.comp (M.pair save emit) read) (fun x => (r.correct x).symm),
    sum_time (sum_time copy ht) hu⟩

end HasseJump.WeightedCNF.JumpReduction
