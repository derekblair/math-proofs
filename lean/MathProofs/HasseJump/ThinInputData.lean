import MathProofs.HasseJump.ThinGraph
import MathProofs.HasseJump.SixCycleCode
import MathProofs.HasseTreedepth.Programs

/-! # The thin Hitting Set table as coded input

Include both dimensions, even when there are no sets or no rows.
Each of the m lists has q entries. Zero indicates an absent cell,
and j+1 specifies column j.
-/

namespace HasseJump.Thin
open HasseTreedepth Param

structure Grid where
  q : ℕ
  m : ℕ
  cells : Input q m

abbrev RawGrid := ℕ × ℕ × List (List ℕ)

namespace Grid

private def digit {q : ℕ} (v : Option (Fin q)) := v.elim 0 (fun j => j.val + 1)

private theorem digit_injective {q : ℕ} : Function.Injective (digit (q := q)) := by
  rintro (_|i) (_|j) h
  · rfl
  · change 0 = j.val + 1 at h
    omega
  · change i.val + 1 = 0 at h
    omega
  · change i.val + 1 = j.val + 1 at h
    exact congrArg some (Fin.ext (Nat.add_right_cancel h))

def raw (x : Grid) : RawGrid :=
  (x.q,x.m,(List.finRange x.m).map fun c =>
    (List.finRange x.q).map fun r => digit (x.cells c r))

private theorem read_digit {A : Type} {n : ℕ} (f : Fin n → A) (i : Fin n) (d : A) :
    ((List.finRange n).map f).getD i.val d = f i := by
  have hi : i.val < (List.finRange n).length := by simp
  refine (getD_map f d hi).trans (congrArg f ?_)
  apply Fin.ext
  simp [List.getElem_finRange]

theorem read_cell (x : Grid) (c : Fin x.m) (r : Fin x.q) :
    (x.raw.2.2.getD c.val []).getD r.val 0 = (x.cells c r).elim 0 (fun j => j.val + 1) := by
  change (((List.finRange x.m).map fun i =>
    (List.finRange x.q).map fun j => digit (x.cells i j)).getD c.val []).getD r.val 0 =
      digit (x.cells c r)
  rw [read_digit _ c,read_digit _ r]

/-- The same fallback column is used for the witness arcs and the decoded word. -/
theorem read_column (x : Grid) (c : Fin x.m) (r : Fin x.q) :
    let d := (x.raw.2.2.getD c.val []).getD r.val 0
    (bif decide (d = 0) then r.val else d-1) = (column x.cells c r).val := by
  dsimp only
  rw [read_cell,column]
  cases x.cells c r with
  | none => rfl
  | some j =>
    change (bif decide (j.val+1 = 0) then r.val else j.val+1-1) = j.val
    simp

/-- A missing cell never passes the final positive-digit test. -/
theorem present_iff (x : Grid) (c : Fin x.m) (r j : Fin x.q) :
    (x.raw.2.2.getD c.val []).getD r.val 0 = j.val+1 ↔ x.cells c r = some j := by
  rw [read_cell]
  change digit (x.cells c r) = digit (some j) ↔ _
  exact digit_injective.eq_iff

theorem raw_injective : Function.Injective raw := by
  rintro ⟨q,m,I⟩ ⟨q',m',J⟩ h
  simp only [raw,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,h⟩ := h
  have eq : I = J := by
    funext c r
    exact digit_injective (congrFun (map_finRange_injective
      (congrFun (map_finRange_injective h) c)) r)
  rw [eq]

instance : Code Grid := Code.via raw raw_injective

theorem pts_raw {M : CostModel} : PTS M raw :=
  PTS.ident.recode (g := raw) fun _ => rfl

private theorem table_size (x : Grid) :
    csize x.raw.2.2 ≤ x.m * (x.q * (x.q+1) + x.q + 1) + x.m + 1 := by
  have row : ∀ l ∈ x.raw.2.2, csize l ≤ x.q * (x.q+1) + x.q + 1 := by
    intro l hl
    change l ∈ (List.finRange x.m).map (fun c =>
      (List.finRange x.q).map fun r => digit (x.cells c r)) at hl
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hl
    rw [csize_list,List.length_map,List.length_finRange]
    have bound := sum_map_le_of_mem (B := x.q+1)
      (l := (List.finRange x.q).map fun r => digit (x.cells c r)) (v := csize) (by
        intro d hd
        obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd
        rw [csize_nat]
        cases x.cells c r with
        | none => exact Nat.succ_le_succ (Nat.zero_le _)
        | some j => exact Nat.succ_le_succ j.isLt)
    rw [List.length_map,List.length_finRange] at bound
    omega
  have len : x.raw.2.2.length = x.m := by simp [raw]
  have bound := sum_map_le_of_mem row
  rw [len] at bound
  rw [csize_list,len]
  omega

theorem input_size : PolyIn (fun x : Grid => csize x) (fun x => x.q + x.m) := by
  have q : PolyIn Grid.q (fun x => x.q + x.m) :=
    PolyIn.self.mono fun x => Nat.le_add_right x.q x.m
  have m : PolyIn Grid.m (fun x => x.q + x.m) :=
    PolyIn.self.mono fun x => Nat.le_add_left x.m x.q
  have row := ((q.mul (q.add (PolyIn.const 1))).add q).add (PolyIn.const 1)
  refine ((((m.mul row).add m).add (q.add m)).add (PolyIn.const 5)).mono fun x => ?_
  change csize (x.q,x.m,x.raw.2.2) ≤ _
  rw [csize_prod,csize_prod,csize_nat,csize_nat]
  have := table_size x
  omega

end Grid
end HasseJump.Thin
