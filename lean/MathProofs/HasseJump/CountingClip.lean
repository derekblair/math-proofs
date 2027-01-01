import MathProofs.HasseJump.CountingCompose

/-! # A bounded representative of each position question

A position is a natural leaf charged by bit length in the target.
Even if its value is enormous, one comparison suffices to replace it
by a position at most N²+1. The order and promises are unchanged.
-/

namespace HasseJump.CountingPosition.Flat
open HasseTreedepth Param
open HasseJump.AnchorOrder (Four fours countFour Batch)

def limit (y : Four) := fours.size y * fours.size y + 1

def clip (q : Four × ℕ) := (q.1,min q.2 (limit q.1))

theorem clip_answer (q : Four × ℕ) : target.answer (clip q) = target.answer q := by
  apply Bool.eq_iff_iff.mpr
  refine (target.answer_eq_true (clip q)).trans (Iff.trans ?_ (target.answer_eq_true q).symm)
  change digit 2 (countFour q.1) (min q.2 (limit q.1)) = 1 ↔ digit 2 (countFour q.1) q.2 = 1
  by_cases h : q.2 ≤ limit q.1
  · rw [min_eq_left h]
  · have le : limit q.1 ≤ q.2 := le_of_not_ge h
    have bits : countFour q.1 < 2^(limit q.1) := Nat.size_le.mp (Batch.answer_bits q.1)
    rw [min_eq_right le,digit_eq_zero_of_ge bits le_rfl,digit_eq_zero_of_ge bits le]

theorem four_code (y : Four) : csize y ≤ 12*(fours.size y+1)^2 := by
  have valid := y.val.property.2.1
  have jump : y.val.val.2.2 ≤ y.val.val.1.code.N := by
    rw [← y.val.property.2.2.2.2.1,jumpNumber]
    exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have len : y.val.val.2.1.length ≤ y.val.val.1.code.N := by
    rw [valid.2]
    simpa only [Fintype.card_fin] using
      Finset.card_le_univ (deletionSet y.val.val.1.code.N y.val.val.2.1)
  have l := csize_le_of_entries valid.1
  have p := PosetCode.csize_le y.val.val.1.code
  change csize y.val.val.1.code + (csize y.val.val.2.1 + (y.val.val.2.2+1) + 1) + 1 ≤
    12*(y.val.val.1.code.N+1)^2
  nlinarith [Nat.mul_le_mul_right y.val.val.1.code.N len]

theorem clip_code (q : Four × ℕ) : csize (clip q) ≤ 16*(target.size q+1)^2 := by
  have b := four_code q.1
  have le : min q.2 (limit q.1) ≤ fours.size q.1 * fours.size q.1 + 1 := min_le_right _ _
  have n : fours.size q.1 ≤ target.size q := Nat.le_add_right _ _
  rw [clip,csize_prod,csize_nat]
  refine le_trans ?_ (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.succ_le_succ n) 2))
  nlinarith

theorem clip_time {M : CostModel} :
    ∃ t, M.Runs clip t ∧ PolyIn t target.size := by
  have raw : PTS M fun y : Four => y.val.val := PTS.ident.recode fun _ => rfl
  have n : PTS M fun y : Four => fours.size y := (raw.fst'.comp pts_posetCode).comp pts_N
  have w : PTS M limit := (n.mul n).add (PTS.const 1)
  obtain ⟨_,make,time⟩ := w.1
  obtain ⟨a,instancePart⟩ := M.fst (α := Four) (β := ℕ)
  obtain ⟨b,index⟩ := M.snd (α := Four) (β := ℕ)
  have bound := M.comp instancePart make
  have test := M.comp (M.pair index bound) M.le
  have run := M.pair instancePart (M.branch test index bound)
  have code : PolyIn (fun q : Four × ℕ => csize q.1) target.size :=
    ⟨12,2,fun q => (four_code q.1).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right _ q.2.size)) _))⟩
  have cost := (PolyIn.const a).add (PolyIn.comp (f := Prod.fst) time code)
  have i : PolyIn (fun q : Four × ℕ => q.2.size) target.size :=
    PolyIn.self.mono fun q => Nat.le_add_left _ _
  have l : PolyIn (fun q : Four × ℕ => (limit q.1).size) target.size := by
    refine (PolyIn.comp (f := Prod.fst) w.2 code).mono fun q => ?_
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)
  have bits := (i.add l).add (PolyIn.const 1)
  have cmp : PolyIn (fun q : Four × ℕ => Op.cost q.2 (limit q.1)) target.size :=
    (bits.mul bits).mono fun _ => (pow_two _).le
  have branch := ((((PolyIn.const b).add cost).add cmp).add (PolyIn.const b)).add cost
  refine ⟨_,M.of_eq run ?_,(PolyIn.const a).add branch⟩
  intro q
  change (q.1,min q.2 (limit q.1)) =
    (q.1,bif decide (q.2 ≤ limit q.1) then q.2 else limit q.1)
  by_cases h : q.2 ≤ limit q.1
  · simp [h,min_eq_left h]
  · simp [h,min_eq_right (le_of_not_ge h)]

end HasseJump.CountingPosition.Flat
