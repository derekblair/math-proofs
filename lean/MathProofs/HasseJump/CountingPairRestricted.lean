import MathProofs.HasseJump.CountingPairSharp

/-! # Restricting the decision target to the factorial bit interval

Only the number of vertices enters the new size field. For an
out-of-range position use a fixed no-instance at parameter zero.
Clipping precedes the polynomial test on the written code.
-/

namespace HasseJump.CountingPosition.Paired
open HasseTreedepth Param Flat
open AnchorOrder (fours countFour)

abbrev Valid := {q : Question // relevant q = true}

instance : Code Valid := Code.via Subtype.val Subtype.val_injective

noncomputable def restricted : ParamProblem where
  I := Valid
  size q := fours.size q.val.1
  param q := target.param q.val
  Yes q := target.Yes q.val

theorem valid_code (q : Valid) : csize q ≤ 16 * (restricted.size q + 1)^2 := by
  have le : q.val.2 < fours.size q.val.1 * fours.size q.val.1 + 1 :=
    relevant_limit q.val q.property
  change csize q.val.1 + (q.val.2 + 1) + 1 ≤ 16 * (fours.size q.val.1 + 1)^2
  nlinarith [four_code q.val.1]

theorem negative : ∃ q : Valid, restricted.size q = 4 ∧ restricted.param q = 0 ∧
    ¬ restricted.Yes q := by
  obtain ⟨y,sz,zero,count⟩ := attains 2
  have ok : relevant (y,0) = true := by
    change decide (0 < span (fours.size y / 2)) = true
    rw [sz]
    decide
  refine ⟨⟨(y,0),ok⟩,sz,zero,?_⟩
  change ¬ digit 2 (countFour y) 0 = 1
  rw [count]
  decide

noncomputable def guardAt (q : Question) : Valid :=
  if h : relevant q = true then ⟨q,h⟩ else negative.choose

theorem guardAt_correct (q : Question) : target.Yes q ↔ restricted.Yes (guardAt q) := by
  by_cases h : relevant q = true
  · rw [guardAt,dif_pos h] <;> exact Iff.rfl
  · rw [guardAt,dif_neg h]
    have no : ¬ target.Yes q := by
      intro yes
      exact Bool.false_ne_true ((irrelevant q h).symm.trans ((target.answer_eq_true q).mpr yes))
    exact iff_of_false no negative.choose_spec.2.2

theorem guardAt_time {M : CostModel} : PTS M guardAt := by
  refine (PTS.cond' pts_relevant PTS.ident (PTS.const negative.choose.val)).recode fun q => ?_
  by_cases h : relevant q = true
  · rw [guardAt,dif_pos h,h,Bool.cond_true] <;> rfl
  · rw [guardAt,dif_neg h,Bool.eq_false_iff.mpr h,Bool.cond_false] <;> rfl

theorem guarded_time {M : CostModel} :
    FPTComputable M target.toParameterized (fun q => guardAt (clip q)) := by
  obtain ⟨_,trim,time⟩ := clip_time (M := M)
  obtain ⟨_,run,bound⟩ := (guardAt_time (M := M)).1
  have size : PolyIn (fun q => csize (clip q)) target.size := ⟨16,2,clip_code⟩
  obtain ⟨c,d,lim⟩ := time.add (PolyIn.comp (f := clip) bound size)
  exact ⟨_,M.comp trim run,fun _ => c,d,lim⟩

noncomputable def toRestricted (M : CostModel) : FPTReduction M target restricted where
  map q := guardAt (clip q)
  correct q := by
    rw [← guardAt_correct,← target.answer_eq_true q,← target.answer_eq_true (clip q)]
    exact iff_of_eq (congrArg (fun b => b = true) (clip_answer q).symm)
  computable := guarded_time
  paramBound := id
  param_le q := by
    by_cases h : relevant (clip q) = true
    · rw [guardAt,dif_pos h] <;> exact le_rfl
    · rw [guardAt,dif_neg h,negative.choose_spec.2.1]
      exact Nat.zero_le _
  size_le := by
    refine ⟨fun _ => 4,1,fun q => ?_⟩
    dsimp only
    rw [pow_one]
    by_cases h : relevant (clip q) = true
    · rw [guardAt,dif_pos h]
      change fours.size q.1 ≤ 4 * (fours.size q.1 + q.2.size + 1)
      omega
    · rw [guardAt,dif_neg h,negative.choose_spec.1]
      omega

noncomputable def forgetBound (M : CostModel) : FPTReduction M restricted target where
  map q := q.val
  correct _ := Iff.rfl
  computable := by
    have erase : PT M fun q : Valid => q.val := PT.ident.recode fun _ => rfl
    exact FPTComputable.of_pt erase ⟨16,2,valid_code⟩
  paramBound := id
  param_le _ := le_rfl
  size_le := ⟨fun _ => 16,2,fun q => (target_size q.val).trans (valid_code q)⟩

theorem restricted_iff {M : CostModel} :
    FPT M restricted ↔ FPTComputable M fours countFour :=
  ⟨fun h => four_iff.mp ((toRestricted M).fpt h),
    fun h => (forgetBound M).fpt (four_iff.mpr h)⟩

end HasseJump.CountingPosition.Paired
