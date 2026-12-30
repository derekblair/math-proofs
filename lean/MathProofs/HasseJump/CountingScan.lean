import MathProofs.HasseJump.CountingPosition

/-! # Reassembling a count using only decisions at individual positions

The computed width supplies a list of positions before any answer is
known. The instance is the shared environment for the list map. There is
no comparison of its code size with the size field of the problem.
-/

namespace HasseJump.CountingPosition
open HasseTreedepth Param CountingEncode WeightedCNF
open HasseJump.AnchorOrder.Batch (unpack_time unpack_digits digit_size)

theorem row_eq (a w : ℕ) :
    ((List.range w).map fun i => digit 2 a i) = digits w 2 a := by
  refine List.ext_getElem (by rw [List.length_map,List.length_range,digits_length])
    fun i _ hi => ?_
  have lt : i < w := by simpa only [digits_length] using hi
  rw [List.getElem_map,List.getElem_range,← List.getD_eq_getElem _ 0 hi,digits_getD _ _ _ _ lt] <;> rfl

variable {M : CostModel} {B : Parameterized} {f w : B.I → ℕ}

theorem digit_time (h : FPT M (problem B f)) :
    FPTComputable M (problem B f).toParameterized (fun z => digit 2 (f z.1) z.2) := by
  obtain ⟨A,correct,_,run,cost⟩ := h
  refine ⟨_,M.recode run ?_,cost⟩
  intro z
  have eq : A z = decide (digit 2 (f z.1) z.2 = 1) :=
    Bool.eq_iff_iff.mpr ((correct z).trans (show digit 2 (f z.1) z.2 = 1 ↔
      decide (digit 2 (f z.1) z.2 = 1) = true from decide_eq_true_iff.symm))
  rw [eq,digit_code]

private theorem scan_bound {u : B.I × ℕ → ℕ}
    (hu : FPTBound (problem B f).toParameterized u) (hw : FPTBound B w) :
    FPTBound B fun x =>
      ((List.range (w x)).map fun i => u (x,i)).sum + (List.range (w x)).length + 1 := by
  obtain ⟨g,e,cost⟩ := hu
  have input : FPTBound B B.size := ⟨fun _ => 1,1,fun _ => by simp⟩
  obtain ⟨a,d,sz⟩ := sum_time input hw
  obtain ⟨b,j,count⟩ := hw
  let factor := fun k => Param.sup g k * (a k+1)^e
  have total : FPTBound B (fun x => ((List.range (w x)).map fun i => u (x,i)).sum) := by
    refine ⟨fun k => b k * factor k,j+d*e,fun x => ?_⟩
    have each (i : ℕ) (hi : i ∈ List.range (w x)) :
        u (x,i) ≤ factor (B.param x) * (B.size x+1)^(d*e) := by
      have le : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
      have cap := Nat.add_le_add_left (le.trans (List.mem_range.mp hi).le) (B.size x)
      exact (cost (x,i)).trans (query_bound g e (le_refl (B.param x)) (cap.trans (sz x)))
    refine (sum_map_le_of_mem (v := fun i => u (x,i)) each).trans ?_
    rw [List.length_range]
    refine (Nat.mul_le_mul_right _ (count x)).trans_eq ?_
    dsimp only
    rw [pow_add]
    ac_rfl
  have len : FPTBound B (fun x => (List.range (w x)).length) :=
    ⟨b,j,fun x => by simpa only [List.length_range] using count x⟩
  have one : FPTBound B (fun _ => 1) := ⟨fun _ => 1,0,fun _ => by simp⟩
  exact sum_time (sum_time total len) one

theorem scan_time (h : FPT M (problem B f)) (make : FPTComputable M B w)
    (hw : FPTBound B w) : FPTComputable M B (fun x => digits (w x) 2 (f x)) := by
  obtain ⟨_,run,hu⟩ := digit_time h
  obtain ⟨_,width,ht⟩ := make
  obtain ⟨a,keep⟩ := M.ident (α := B.I)
  obtain ⟨c,e,range⟩ := M.range
  have p : PolyIn (fun n : ℕ => c * (n+1)^e) id := ⟨c,e,fun _ => le_rfl⟩
  have copy : FPTBound B (fun _ => a) := ⟨fun _ => a,0,fun _ => by simp⟩
  have prep := sum_time copy (sum_time ht (charge (B := B) w p hw))
  have alg := M.comp (M.pair keep (M.comp width range)) (M.map run)
  exact ⟨_,M.of_eq alg (fun x => (row_eq (f x) (w x)).symm),
    sum_time prep (scan_bound (f := f) hu hw)⟩

theorem counter_iff (h : HasWidth M B f) :
    FPT M (problem B f) ↔ FPTComputable M B f := by
  refine ⟨fun test => ?_,of_counter h⟩
  obtain ⟨w,make,hw,le⟩ := h
  obtain ⟨_,run,ht⟩ := scan_time test make hw
  obtain ⟨_,read,pt⟩ := (unpack_time (M := M)).1
  have p : PolyIn (fun n : ℕ => 3*n+1) id :=
    ((PolyIn.const 3).mul PolyIn.self).add (PolyIn.const 1)
  have size : FPTBound B (fun x => csize (digits (w x) 2 (f x))) := by
    obtain ⟨g,e,b⟩ := charge (B := B) w p hw
    exact ⟨g,e,fun x => (digit_size _ _).trans (b x)⟩
  have cost := charge (B := B) (fun x => digits (w x) 2 (f x)) pt size
  exact ⟨_,M.of_eq (M.comp run read) (fun x => (unpack_digits _ _ (Nat.size_le.mp (le x))).symm),
    sum_time ht cost⟩

open HasseJump.AnchorOrder (fours countFour Batch)

theorem four_iff :
    FPT M (problem fours countFour) ↔ FPTComputable M fours countFour :=
  counter_iff Batch.counter_width

theorem source_iff {P : Problem} (h : SharpW1 M P) :
    FPT M (problem P.base P.value) ↔ FPTComputable M P.base P.value :=
  counter_iff (source_width h)

end HasseJump.CountingPosition
