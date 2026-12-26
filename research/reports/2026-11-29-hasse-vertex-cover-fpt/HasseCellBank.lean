import HasseScalarReturn

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Records
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- The first bank receives child results. Subsequent levels can alternate
banks so that writes leave every source coefficient available. -/
def cellsOn (other : Bool) : Table Reg :=
  ⟨if other then work 26 else recordStack true,work 27,pw,work 28,work 29,work 30,total⟩

def cellWords (W : ℕ) (xs : List ℤ) := (xs.map (enc W)).flatten

theorem stored_cells {w : ℕ} {s : Store Reg} {xs : List ℤ}
    (h : s (cellsOn false).tab = cellWords (w+1) xs) (y : ℤ) :
    stored s true w y (cellsOn false).tab = cellWords (w+1) (y :: xs) := by
  change (s[recordStack true ↦ enc (w+1) y ++ s (recordStack true)]) (recordStack true) = _
  rw [Function.update_self]
  exact congrArg (enc (w+1) y ++ ·) h

structure CellAddress (other : Bool) (s : Store Reg) (W i : ℕ) (xs older : List ℤ) : Prop where
  table : s (cellsOn other).tab = cellWords W (xs ++ older)
  index : s (work 27) = unary i
  width : s pw = unary W
  count : s (work 28) = []
  buffer : s (work 29) = []
  scratch : s (work 30) = []

variable {other : Bool} {s : Store Reg} {W i : ℕ} {xs older : List ℤ}

private theorem lengths (W : ℕ) (l : List ℤ) : ∀ x ∈ l.map (enc W), x.length = W := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact enc_length _ _

theorem CellAddress.read (h : CellAddress other s W i xs older) (hi : i < xs.length) :
    Runs (readFlow (cellsOn other)) s
      (s[work 27 ↦ []][total ↦ enc W (xs.get ⟨i,hi⟩) ++ s total]) (readCost i W) := by
  have lt : i < ((xs ++ older).map (enc W)).length := by
    rw [List.length_map,List.length_append]; omega
  have run := readFlow_runs (cellsOn other) (by cases other <;> decide) W _
    (lengths W (xs ++ older)) i lt h.table h.index h.width h.count h.buffer h.scratch
  rw [List.getElem_map,List.getElem_append_left hi] at run
  exact run

theorem CellAddress.write (h : CellAddress other s W i xs older) (hi : i < xs.length)
    (y : ℤ) (tail : List Bool) (word : s total = enc W y ++ tail) :
    Runs (writeFlow (cellsOn other)) s
      (s[(cellsOn other).tab ↦ cellWords W (xs.set i y ++ older)][work 27 ↦ []][total ↦ tail])
      (writeCost i W) := by
  have lt : i < ((xs ++ older).map (enc W)).length := by
    rw [List.length_map,List.length_append]; omega
  have run := writeFlow_runs (cellsOn other) (by cases other <;> decide) W _
    (lengths W (xs ++ older)) i lt (enc W y) tail (enc_length _ _)
    h.table h.index h.width h.count h.buffer h.scratch word
  rw [← List.map_set,List.set_append_left i y hi] at run
  exact run

end HasseCounting.Stack.SampleSweep
