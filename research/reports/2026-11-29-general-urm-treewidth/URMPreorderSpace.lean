import URMPreorderPrefix
import URMForkStepTurn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open Forest.Stream.Returns (Head getBit)
open Forest.Stream.OperandTape (getWord vacate_length)
open Sequential.Serial.Ribbon.Spindle (cells)
variable {b d : ℕ}

theorem name_cells (d : ℕ) (h : Head) : cells (name d h).2 = cells h := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    obtain ⟨xs,f⟩ := h
    cases xs <;> simp only [name,getBit,Option.getD,ih] <;>
      simp only [cells,List.length_cons] <;> omega

theorem pop_cells (n : ℕ) (s g a : List Bool) (p : ℕ) :
    cells (getWord n s g a p).pos = s.length+g.length := by
  induction n generalizing s g a p with
  | zero => rfl
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons x s => rw [getWord,ih,List.length_cons,List.length_cons]; omega

def space (u : Cursor b d) := cells u.input + u.out.length + cells u.saved

theorem resume_cells (b d : ℕ) (h : Head) (dst : List Bool) (s : Head) (p : ℕ) :
    space (resume b d h dst s p) = cells h + dst.length + cells s := by
  unfold resume
  split
  · rfl
  · simp only [space,restore,pop_cells] <;> rfl

/-- Every dispatch preserves vacated cells. This also holds on
short inputs and partial frames, independently of prefix validity. -/
theorem step_grows (v : Cursor b d) : space v ≤ space (step v) := by
  obtain ⟨o,⟨xs,f⟩,dst,⟨s,g⟩,p⟩ := v
  cases o with
  | none => exact le_rfl
  | some r =>
    cases xs with
    | nil => exact le_rfl
    | cons a xs =>
      cases xs with
      | nil => cases a <;> exact le_rfl
      | cons x xs =>
        cases a <;> cases x
        · rw [step,resume_cells]
          simp only [space,cells,List.length_cons]
          omega
        · simp only [space,step,save_eq,cells,List.length_cons,List.length_append,
            List.length_reverse,vacate_length]
          omega
        · cases xs with
          | nil => exact le_rfl
          | cons drop xs =>
            simp only [space,step,name_cells,address_eq,List.length_append]
            simp only [cells,List.length_cons]
            omega
        · simp only [space,step,name_cells,address_eq,send_eq,List.length_append]
          simp only [cells,List.length_cons]
          omega

theorem run_grows (v : Cursor b d) (n : ℕ) : space v ≤ space (run n v) := by
  induction n generalizing v with
  | zero => exact le_rfl
  | succ n ih => exact (step_grows v).trans (ih (step v))

theorem run_peak (v : Cursor b d) (n i : ℕ) (halt : (run n v).bank = none) :
    space (run i v) ≤ space (run n v) := by
  rcases le_total i n with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add]
    exact run_grows _ _
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add]
    generalize run n v = u at halt ⊢
    obtain ⟨o,y,dst,s,p⟩ := u
    change o = none at halt
    subst o
    rw [stopped] <;> exact le_rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.name_cells
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.pop_cells
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.resume_cells
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.step_grows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.run_grows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.run_peak
