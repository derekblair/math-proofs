import MathProofs.HasseJump.CountingTapeSolve

/-! # A single Boolean list, with offsets computed from the question widths

Each row starts after all earlier positions, including their padding.
There are no separators or tags on the answer list.
-/

namespace HasseJump.CountingPosition.Flat
open HasseTreedepth Param
open HasseJump.AnchorOrder (Four fours countFour)

def offset (ns : List ℕ) (i : ℕ) :=
  ((List.range i).map fun j => ns.getD j 0).sum

def layout (ns : List ℕ) : List (List ℕ) :=
  (List.range ns.length).map fun i =>
    (List.range (ns.getD i 0)).map fun j => offset ns i + j

def restore (ns : List ℕ) (y : List Bool) : Tape :=
  (layout ns).map fun row => row.map fun i => y.getD i false

theorem layout_cons (n : ℕ) (ns : List ℕ) :
    layout (n :: ns) = List.range n :: (layout ns).map (List.map (n + ·)) := by
  have step (i : ℕ) : offset (n :: ns) (i+1) = n + offset ns i := by
    unfold offset
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.getD_cons_zero,List.map_map]
    simp only [Function.comp_def,List.getD_cons_succ]
  have start : offset (n :: ns) 0 = 0 := rfl
  unfold layout
  rw [List.length_cons,List.range_succ_eq_map,List.map_cons]
  simp only [List.map_map,Function.comp_def,List.getD_cons_zero,List.getD_cons_succ,
    start,step,Nat.zero_add,Nat.add_assoc,List.map_id']

/-- The addresses visit each position exactly once in occurrence order. -/
theorem layout_flatten (ns : List ℕ) : (layout ns).flatten = List.range ns.sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [layout_cons,List.flatten_cons,← List.map_flatten,ih,List.sum_cons,List.range_add]

private theorem shift (a b : List Bool) (i : ℕ) :
    (a ++ b).getD (a.length + i) false = b.getD i false := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.cons_append,List.length_cons,Nat.succ_add,List.getD_cons_succ,ih]

theorem restore_flatten (xs : Tape) :
    restore (xs.map List.length) xs.flatten = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have first : ((List.range a.length).map fun i => (a ++ xs.flatten).getD i false) = a := by
      refine List.ext_getElem (by simp) fun i _ hi => ?_
      rw [List.getElem_map,List.getElem_range,HasseTreedepth.List.getD_append_left' false hi,
        List.getD_eq_getElem _ false hi]
    rw [restore,List.map_cons,List.flatten_cons,layout_cons,List.map_cons,first]
    simp only [List.map_map,Function.comp_def,shift]
    exact congrArg (List.cons a) ih

def questions (rows : List Row) : List (Four × ℕ) := (rows.map Prod.snd).flatten

def lengths (rows : List Row) := rows.map fun z => z.2.length

noncomputable abbrev target := problem fours countFour

theorem question_length (rows : List Row) : (questions rows).length = (lengths rows).sum := by
  simp only [questions,List.length_flatten,List.map_map,lengths,Function.comp_def]

theorem genuine (rows : List Row) :
    restore (lengths rows) ((questions rows).map target.answer) = rows.map results := by
  have eq (p : Four × ℕ) :
      target.answer p = decide (digit 2 (countFour p.1) p.2 = 1) :=
    Bool.eq_iff_iff.mpr ((target.answer_eq_true p).trans (decide_eq_true_iff (p := digit 2 (countFour p.1) p.2 = 1)).symm)
  have answers : (questions rows).map target.answer = (rows.map results).flatten := by
    change ((rows.map Prod.snd).flatten.map (fun p : Four × ℕ => target.answer p)) = _
    rw [List.map_flatten,List.map_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro z _
    change z.2.map target.answer = z.2.map (fun p => decide (digit 2 (countFour p.1) p.2 = 1))
    exact List.map_congr_left fun p _ => eq p
  have shape : lengths rows = (rows.map results).map List.length := by
    simp only [lengths,List.map_map,results,Function.comp_def,List.length_map]
  rw [answers,shape,restore_flatten]

end HasseJump.CountingPosition.Flat
