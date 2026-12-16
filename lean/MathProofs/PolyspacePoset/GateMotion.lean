import MathProofs.PolyspacePoset.DataWindow

/-! The flag is the only register used to compute a gate. A
two-input NAND uses it to retain the first bit across the second
round trip. The final write clears the flag. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

variable {k i : ℕ} {g : Gate}

theorem read_head (h : i < k) (m : Memory) (a : Bool) :
    Runs (visit i .read) [] (dataBits k m) a [] (dataBits k m) (m i) := by
  have j := visit_run (m := m) (o := .read) (v := m i) (a := a) (b := m i) h
    (fun _ _ => runs_one rfl (fun _ _ => rfl) (fun _ => rfl))
  rw [← data_at h] at j
  exact j

theorem nand_head (h : i < k) (m : Memory) (a : Bool) :
    Runs (visit i .nand) [] (dataBits k m) a [] (dataBits k m) (!(a && m i)) := by
  have j := visit_run (m := m) (o := .nand) (v := m i) (a := a) (b := !(a && m i)) h
    (fun _ _ => runs_one rfl (fun _ _ => rfl) (fun _ => rfl))
  rw [← data_at h] at j
  exact j

theorem write_head (h : i < k) (m : Memory) (a : Bool) :
    Runs (visit i .write) [] (dataBits k m) a [] (dataBits k (store m i a)) false := by
  rw [written_at h]
  exact visit_run h (fun _ _ => runs_one rfl (fun _ _ => rfl) (fun _ => rfl))

def wire : Gate → Script
  | .lit b => [.set b]
  | .load j => visit j .read
  | .nand a b => visit a .read ++ visit b .nand

def assign (i : ℕ) (g : Gate) := wire g ++ visit i .write

theorem gate_run (h : g.high ≤ k) (m : Memory) :
    Runs (wire g) [] (dataBits k m) false [] (dataBits k m) (g.read m) := by
  cases g with
  | lit b => exact runs_one rfl (fun _ _ => rfl) (fun _ => rfl)
  | load i => exact read_head h m false
  | nand i j =>
    obtain ⟨a,b⟩ := max_le_iff.mp h
    exact (read_head a m false).thenRun (nand_head b m _)

theorem assign_run (h : max (i+1) g.high ≤ k) (m : Memory) :
    Runs (assign i g) [] (dataBits k m) false [] (dataBits k (store m i (g.read m))) false :=
  (gate_run (max_le_iff.mp h).2 m).thenRun (write_head (max_le_iff.mp h).1 m _)

theorem assign_size (h : max (i+1) g.high ≤ k) : (assign i g).length ≤ 6*k+3 := by
  cases g <;> simp only [Gate.high,assign,wire,List.length_append,List.length_singleton,
    visit_length] at * <;> omega

end PolyspacePoset.Store.Physical
