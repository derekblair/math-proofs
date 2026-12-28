import MathProofs.HasseJump.CountingMailWord

/-! # Untagged Boolean answers in row order

The caller fixes both address coordinates before receiving the answers.
The tape carries no tags, widths or instances. Missing cells read as
false and surplus cells are ignored.
-/

namespace HasseJump.CountingPosition
open HasseTreedepth Param
open HasseJump.AnchorOrder (Batch countFour fours)

abbrev Tape := List (List Bool)
abbrev AddressRow := Batch.Tagged × List (ℕ × ℕ)

/-- A default needed by the list instruction. Generated row numbers
are always in range. -/
private noncomputable def dummy : Batch.Tagged := Batch.tagged (0,0,0,0,[]) 2

def addressRow (i : ℕ) (q : Batch.Tagged) : AddressRow :=
  (q,(List.range (width q)).map fun j => (i,j))

noncomputable def addresses (qs : List Batch.Tagged) :=
  (List.range qs.length).map fun i => addressRow i (qs.getD i dummy)

def sample (y : Tape) (p : ℕ × ℕ) := ((y.getD p.1 []).getD p.2 false).toNat

def fillRow (y : Tape) (z : AddressRow) := (z.1,z.2.map (sample y))

noncomputable def fill (qs : List Batch.Tagged) (y : Tape) : Batch.Mail :=
  (addresses qs).map (fillRow y)

noncomputable def results (z : Row) : List Bool :=
  z.2.map fun p => decide (digit 2 (countFour p.1) p.2 = 1)

noncomputable def tape (qs : List Batch.Tagged) : Tape :=
  (qs.map expand).map results

theorem pts_addresses {M : CostModel} : PTS M addresses := by
  have raw : PTS M fun q : Batch.Tagged => q.2.val.val := PTS.snd.recode fun _ => rfl
  have n : PTS M fun q : Batch.Tagged => fours.size q.2 :=
    (raw.fst'.comp pts_posetCode).comp pts_N
  have w : PTS M width := (n.mul n).add (PTS.const 1)
  have q : PTS M fun z : List Batch.Tagged × ℕ => z.1.getD z.2 dummy :=
    PTS.getD' PTS.fst PTS.snd dummy
  have cells : PTS M fun z : List Batch.Tagged × ℕ =>
      (List.range (width (z.1.getD z.2 dummy))).map fun j => (z.2,j) :=
    PTS.map₂ (F := fun (z : List Batch.Tagged × ℕ) (j : ℕ) => (z.2,j))
      (q.comp w).range' (PTS.fst.snd'.pair PTS.snd)
  exact PTS.map₂ (F := fun (qs : List Batch.Tagged) i => addressRow i (qs.getD i dummy))
    (PTS.range' (PTS.length' PTS.ident)) (q.pair cells)

private theorem read_row (q : Batch.Tagged) (i : ℕ) (y : Tape)
    (hy : y.getD i [] = results (expand q)) :
    fillRow y (addressRow i q) = reply (expand q) := by
  refine Prod.ext rfl ?_
  simp only [fillRow,addressRow,reply,expand,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro j hj
  have lt : j < (results (expand q)).length := by
    simpa only [results,expand,List.length_map,List.length_range] using List.mem_range.mp hj
  simp only [sample]
  rw [hy,List.getD_eq_getElem _ false lt]
  simp only [results,expand,List.getElem_map,List.getElem_range]
  have small : digit 2 (countFour q.2) j < 2 := Nat.mod_lt _ (by decide)
  rcases (show digit 2 (countFour q.2) j = 0 ∨ digit 2 (countFour q.2) j = 1 by omega)
    with h | h <;> rw [h] <;> rfl

theorem fill_tape (qs : List Batch.Tagged) :
    fill qs (tape qs) = (qs.map expand).map reply := by
  simp only [fill,addresses,List.map_map,Function.comp_def]
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  have h : i < qs.length := by simpa only [List.length_map] using hi
  have ht : i < (tape qs).length := by simpa only [tape,List.length_map] using h
  rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem _ dummy h,List.getElem_map]
  apply read_row
  rw [List.getD_eq_getElem _ [] ht,tape,List.getElem_map,List.getElem_map]

private theorem row_size (i : ℕ) (q : Batch.Tagged) (y : Tape) :
    csize (fillRow y (addressRow i q)) ≤ 4 * csize q := by
  let xs := (addressRow i q).2
  have bits (p : ℕ × ℕ) (_ : p ∈ xs) : csize (sample y p) ≤ 2 := by
    rw [csize_nat]
    exact Nat.succ_le_succ (Bool.toNat_le _)
  have sum := sum_map_le_of_mem (v := fun p => csize (sample y p)) bits
  have len : xs.length = width q := by simp [xs,addressRow]
  change csize q + csize (xs.map (sample y)) + 1 ≤ _
  rw [csize_list,List.length_map,List.map_map]
  have w := width_le q
  simp only [Function.comp_def]
  omega

theorem fill_size (qs : List Batch.Tagged) (y : Tape) :
    csize (fill qs y) ≤ 4 * csize qs := by
  let q := fun i => qs.getD i dummy
  have aux (ids : List ℕ) :
      csize (ids.map fun i => fillRow y (addressRow i (q i))) ≤ 4 * csize (ids.map q) := by
    induction ids with
    | nil => simp
    | cons i ids ih =>
      simp only [List.map_cons,csize_cons]
      have := row_size i (q i) y
      omega
  have eq : (List.range qs.length).map q = qs := by
    refine List.ext_getElem (by simp) fun i _ hi => ?_
    rw [List.getElem_map,List.getElem_range]
    exact List.getD_eq_getElem _ dummy hi
  have h := aux (List.range qs.length)
  rw [eq] at h
  unfold fill addresses
  rw [List.map_map]
  exact h

end HasseJump.CountingPosition
