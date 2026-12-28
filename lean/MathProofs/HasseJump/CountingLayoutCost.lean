import MathProofs.HasseJump.CountingLayout

/-! # Regenerating rows without measuring the length of the flat answer

The polynomial for the two maps charges the indices from the generated
layout. In particular the cost of reading the supplied list is bounded
even when its code is much larger than the question code.
-/

namespace HasseJump.CountingPosition.Flat
open HasseTreedepth Param
open HasseJump.AnchorOrder (Four fours)

variable {M : CostModel}

theorem questions_time : PTS M questions := (PTS.map' PTS.snd).comp PTS.flatten

theorem questions_size (rows : List Row) : csize (questions rows) ≤ csize rows := by
  refine (csize_flatten_le (rows.map Prod.snd)).trans ?_
  induction rows with
  | nil => exact le_rfl
  | cons z rows ih =>
    rw [List.map_cons,csize_cons,csize_cons]
    exact Nat.add_le_add_right (Nat.add_le_add (csize_snd_le z) ih) _

theorem target_size (p : Four × ℕ) : target.size p ≤ csize p := by
  have n : fours.size p.1 ≤ csize p.1 :=
    p.1.val.val.1.code.N_le_csize.trans (csize_fst_le p.1.val.val)
  have i : p.2.size ≤ p.2 := Nat.size_le.mpr Nat.lt_two_pow_self
  change fours.size p.1 + p.2.size ≤ csize p.1 + (p.2+1) + 1
  omega

theorem layout_time : PTS M layout := by
  have start : PTS M fun z : List ℕ × ℕ => offset z.1 z.2 :=
    PTS.sum' (PTS.map₂ (F := fun (z : List ℕ × ℕ) j => z.1.getD j 0)
      PTS.snd.range' (PTS.getD' PTS.fst.fst' PTS.snd 0))
  have row : PTS M fun z : List ℕ × ℕ =>
      (List.range (z.1.getD z.2 0)).map fun j => offset z.1 z.2 + j :=
    PTS.map₂ (F := fun (z : List ℕ × ℕ) j => offset z.1 z.2 + j)
      (PTS.getD 0).range' ((PTS.fst.comp start).add PTS.snd)
  exact PTS.map₂ (F := fun (ns : List ℕ) i =>
    (List.range (ns.getD i 0)).map fun j => offset ns i + j)
    PTS.length.range' row

private def localSize {A : Type} [Code A] (z : List Bool × A) := csize z.2

private theorem many {A : Type} [Code A] {v : List Bool × A → ℕ}
    (p : PolyIn v localSize) :
    PolyIn (fun q : List Bool × List A =>
      (q.2.map fun a => v (q.1,a)).sum + q.2.length + 1) localSize := by
  obtain ⟨c,e,h⟩ := p
  have len : PolyIn (fun q : List Bool × List A => q.2.length) localSize :=
    PolyIn.self.mono fun q => length_le_csize q.2
  have each : PolyIn (fun q : List Bool × List A => c * (localSize q + 1)^e) localSize :=
    ⟨c,e,fun _ => le_rfl⟩
  refine (((len.mul each).add len).add (PolyIn.const 1)).mono fun q => ?_
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply sum_map_le_of_mem
  intro a ha
  exact (h (q.1,a)).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (csize_le_of_mem ha)) _))

theorem restore_time :
    ∃ t, M.Runs (fun z : List Bool × List Row => restore (lengths z.2) z.1) t ∧
      PolyIn t (fun z => csize z.2) := by
  have ns : PTS M lengths := PTS.map' PTS.snd.length'
  obtain ⟨⟨_,plan,p⟩,s⟩ := ns.comp layout_time
  obtain ⟨c,e,read⟩ := M.getD false
  obtain ⟨a,keep⟩ := M.fst (α := List Bool) (β := List Row)
  obtain ⟨b,rows⟩ := M.snd (α := List Bool) (β := List Row)
  have bit : PolyIn (fun z : List Bool × ℕ => c * (z.2+1)^e) localSize :=
    ⟨c,e,fun z => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_succ (z.2+1)) _)⟩
  have input : PolyIn (fun z : List Bool × List Row => csize z.2) localSize := PolyIn.self
  have make := PolyIn.comp (f := Prod.snd) p input
  have size := PolyIn.comp (f := Prod.snd) s input
  have scan := PolyIn.comp (f := fun z : List Bool × List Row =>
    (z.1,layout (lengths z.2))) (many (many bit)) size
  have run := M.comp (M.pair keep (M.comp rows plan)) (M.map (M.map read))
  exact ⟨_,run,((PolyIn.const a).add ((PolyIn.const b).add make)).add scan⟩

end HasseJump.CountingPosition.Flat
