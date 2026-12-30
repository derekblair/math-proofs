import MathProofs.HasseJump.CountingTapeCost

/-! # Charging the caller uniformly over all Boolean replies

The caller runs the question generator twice. The second run supplies
the tags and instances used in reconstruction, so there is no assumption
of free retained state. Only correctness requires genuine answers.
-/

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param CountingEncode CountingPosition
open HasseJump.AnchorOrder (Batch)

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

private def withTape (P : Problem) : Parameterized where
  I := P.base.I × Tape
  size z := P.base.size z.1
  param z := P.base.param z.1

private theorem lift_tape {t : P.base.I → ℕ} (h : FPTBound P.base t) :
    FPTBound (withTape P) (fun z => t z.1) := by
  obtain ⟨g,d,b⟩ := h
  exact ⟨g,d,fun z => b z.1⟩

private noncomputable def bindTape (z : P.base.I × Tape) : P.base.I × Batch.Mail :=
  (z.1,fill (r.ask z.1) z.2)

private theorem bind_time :
    FPTComputable M (withTape P) r.bindTape := by
  obtain ⟨t,_,ask,_,g,d,cost⟩ := r.cost
  have ht : FPTBound P.base t := by
    refine ⟨g,d,fun x => ?_⟩
    have := cost x
    dsimp only at this
    omega
  obtain ⟨_,fillRun,p⟩ := fill_time (M := M)
  obtain ⟨a,first⟩ := M.fst (α := P.base.I) (β := Tape)
  obtain ⟨b,raw⟩ := M.snd (α := P.base.I) (β := Tape)
  have fixed (c : ℕ) : FPTBound (withTape P) (fun _ => c) :=
    ⟨fun _ => c,0,fun _ => by simp⟩
  have prep := sum_time (fixed b) (sum_time (fixed a) (lift_tape (P := P) ht))
  have read := CountingPosition.charge (B := withTape P) (fun z => (z.2,r.ask z.1))
    p (lift_tape (P := P) r.question_size)
  exact ⟨_,M.pair first (M.comp (M.pair raw (M.comp first ask)) fillRun),
    sum_time (fixed a) (sum_time prep read)⟩

private theorem bind_cost {t : P.base.I × Batch.Mail → ℕ}
    (h : FPTBound (withMail P) t) :
    FPTBound (withTape P) (fun z => t (r.bindTape z)) := by
  obtain ⟨f,j,b⟩ := r.question_size
  have bounded : FPTBound P.base (fun x => 4 * csize (r.ask x)) :=
    ⟨fun k => 4*f k,j,fun x => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (b x)⟩
  have input : FPTBound P.base P.base.size := ⟨fun _ => 1,1,fun _ => by simp⟩
  obtain ⟨a,d,small⟩ := sum_time input bounded
  obtain ⟨g,e,lim⟩ := h
  refine ⟨fun k => Param.sup g k * (a k+1)^e,d*e,fun z => ?_⟩
  have size := (Nat.add_le_add_left (fill_size (r.ask z.1) z.2) (P.base.size z.1)).trans
    (small z.1)
  exact (lim (r.bindTape z)).trans (query_bound g e (le_refl (P.base.param z.1)) size)

/-- The upper bound does not include the size of the answer tape.
Both time functions belong to this same reduction. -/
def TapeCost : Prop :=
  ∃ (read : P.base.I × Tape → List ℕ) (t : P.base.I → ℕ) (u : P.base.I × Tape → ℕ),
    (∀ x, read (x,tape (r.ask x)) = word (P.value x)) ∧
    M.Runs r.bitRows t ∧ M.Runs read u ∧
    ∃ (g : ℕ → ℕ) (e : ℕ), ∀ x y,
      t x + u (x,y) + csize (r.ask x) + csize (r.bitRows x) + csize (read (x,y)) ≤
        g (P.base.param x) * (P.base.size x+1)^e

theorem tape_cost (h : r.TotalWord) (position : r.PositionCost) : r.TapeCost := by
  obtain ⟨_,t,_,_,ask,_,g,d,bound⟩ := position
  have ht : FPTBound P.base t := by
    refine ⟨g,d,fun x => ?_⟩
    have := bound x
    dsimp only at this
    omega
  obtain ⟨read,u,correct,finish,hu⟩ := h
  obtain ⟨v,prepare,hv⟩ := r.bind_time
  have cost := sum_time (sum_time (lift_tape (P := P) ht) hv) (r.bind_cost hu)
  have size := lift_tape (P := P) (sum_time r.question_size r.bit_size)
  obtain ⟨f,e,lim⟩ := sum_time cost size
  refine ⟨fun z => read (r.bindTape z),_,_,?_,ask,M.comp prepare finish,f,e,fun x y => ?_⟩
  · intro x
    apply correct
    change r.readBits (x,fill (r.ask x) (tape (r.ask x))) = P.value x
    rw [fill_tape]
    exact r.bit_correct x
  · apply le_trans _ (lim (x,y))
    apply le_of_eq
    change t x + (v (x,y) + u (r.bindTape (x,y))) + csize (r.ask x) +
      csize (r.bitRows x) + csize (read (r.bindTape (x,y))) = _
    ac_rfl

end HasseJump.WeightedCNF.JumpReduction
