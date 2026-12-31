import HasseRowSlice

/-! Restrict an ordered list of affine tiles to a half-open interval.
Only the two boundary rows can require horizontal cuts. All other
retained rows stay in compressed families. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.TileSlice
open Replay.Batch
set_option maxHeartbeats 2000000

def takePart (t : Tile) (j : ℕ) : List Tile :=
  let i := t.rowIndex j
  [⟨t.runs,i⟩,⟨front i t.runs (j-Tile.before t.runs i),1⟩]

def dropPart (t : Tile) (j : ℕ) : List Tile :=
  let i := t.rowIndex j
  [⟨back i t.runs (j-Tile.before t.runs i),1⟩,⟨shift t.runs (i+1),t.count-(i+1)⟩]

private theorem single (bs : Row) : (Tile.mk bs 1).expand = expand 0 bs := by
  change expand 0 bs ++ [] = _
  rw [List.append_nil]

private theorem splitRow (bs : Row) (i : ℕ) :
    (Tile.mk bs (i+1)).expand = (Tile.mk bs i).expand ++ expand i bs := by
  simp only [Tile.expand,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem parts (t : Tile) (j : ℕ) (hit : j < t.ticks) :
    (takePart t j).flatMap Tile.expand = t.expand.take j ∧
    (dropPart t j).flatMap Tile.expand = t.expand.drop j := by
  obtain ⟨bs,n⟩ := t
  let i := (Tile.mk bs n).rowIndex j
  obtain ⟨lt,left,right⟩ := (Tile.mk bs n).rowIndex_bounds j hit
  have early : (Tile.mk bs i).expand.length ≤ j := by rw [Tile.length]; exact left
  have late : j ≤ (Tile.mk bs (i+1)).expand.length := by rw [Tile.length]; exact right.le
  have eq := divide bs (i+1) (n-(i+1))
  rw [Nat.add_sub_of_le (show i+1 ≤ n from lt)] at eq
  constructor
  · rw [eq,List.take_append_of_le_length late,splitRow,List.take_append,
      List.take_of_length_le early,Tile.length]
    simp only [takePart,List.flatMap_cons,List.flatMap_nil,List.append_nil,single,front_eq]; rfl
  · rw [eq,List.drop_append_of_le_length late,splitRow,List.drop_append,
      List.drop_eq_nil_of_le early,List.nil_append,Tile.length]
    simp only [dropPart,List.flatMap_cons,List.flatMap_nil,List.append_nil,single,back_eq]; rfl

def keep : List Tile → ℕ → List Tile
  | [],_ => []
  | t :: ts,j => if j < t.ticks then takePart t j else t :: keep ts (j-t.ticks)

def skip : List Tile → ℕ → List Tile
  | [],_ => []
  | t :: ts,j => if j < t.ticks then dropPart t j ++ ts else skip ts (j-t.ticks)

theorem keep_eq (ts : List Tile) (j : ℕ) :
    (keep ts j).flatMap Tile.expand = (ts.flatMap Tile.expand).take j := by
  induction ts generalizing j with
  | nil => simp [keep]
  | cons t ts ih =>
    rw [keep,List.flatMap_cons]
    by_cases h : j < t.ticks
    · have le : j ≤ t.expand.length := by rw [Tile.length]; exact h.le
      rw [ite_eq_left h,(parts t j h).1,List.take_append_of_le_length le]
    · have le : t.expand.length ≤ j := by rw [Tile.length]; exact not_lt.mp h
      rw [ite_eq_right h,List.flatMap_cons,ih,List.take_append,List.take_of_length_le le,Tile.length]

theorem skip_eq (ts : List Tile) (j : ℕ) :
    (skip ts j).flatMap Tile.expand = (ts.flatMap Tile.expand).drop j := by
  induction ts generalizing j with
  | nil => simp [skip]
  | cons t ts ih =>
    rw [skip,List.flatMap_cons]
    by_cases h : j < t.ticks
    · have le : j ≤ t.expand.length := by rw [Tile.length]; exact h.le
      rw [ite_eq_left h,List.flatMap_append,(parts t j h).2,List.drop_append_of_le_length le]
    · have le : t.expand.length ≤ j := by rw [Tile.length]; exact not_lt.mp h
      rw [ite_eq_right h,ih,List.drop_append,List.drop_eq_nil_of_le le,List.nil_append,Tile.length]

def crop (ts : List Tile) (a b : ℕ) := keep (skip ts a) (b-a)

theorem crop_eq (ts : List Tile) (a b : ℕ) :
    (crop ts a b).flatMap Tile.expand = ((ts.flatMap Tile.expand).drop a).take (b-a) := by
  rw [crop,keep_eq,skip_eq]

end HasseCounting.Stack.SampleSweep.Segment.Witness.TileSlice
