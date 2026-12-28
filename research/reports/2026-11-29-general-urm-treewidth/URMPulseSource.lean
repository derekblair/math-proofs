import URMHeadRelease

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open Routing HeadTape

/-- Static layout width m. The moving marker uses m+1 cells at
entry and grows by one at each decision. Nothing wraps. -/
def pad : ℕ → List Bool → List Bool
  | 0, xs => xs
  | k+1, xs => false :: pad k xs

def tape (m j : ℕ) := pad j (true :: pad m [])

theorem pad_size (k : ℕ) (xs : List Bool) : (pad k xs).length = k+xs.length := by
  induction k with
  | zero => simp [pad]
  | succ k ih => simp [pad,ih,Nat.succ_add]

theorem finish (m : ℕ) : release (2*m+1) (tape m m) 0 = ([],2*(2*m+1)) := by
  apply release_all
  simp only [tape,pad_size,List.length_cons,List.length_nil]
  omega

theorem pad_zero (d m : ℕ) (h : d ≤ m) (i : Fin d) :
    (pull d (pad m [])).value i = false := by
  induction d generalizing m with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases i using Fin.cases
      · rfl
      · rename_i j
        simpa only [pad,pull,Fin.cases_succ,List.tail_cons] using ih m (by omega) j

theorem marker (d m j : ℕ) (h : d ≤ m) (i : Fin d) :
    (pull d (tape m j)).value i = decide (i.val = j) := by
  induction d generalizing m j with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases j with
    | zero =>
      cases i using Fin.cases
      · rfl
      · rename_i u
        have z := pad_zero d m (by omega) u
        simp [tape,pad,pull,z]
    | succ j =>
      cases i using Fin.cases
      · rfl
      · rename_i u
        change (pull (d+1) (false::tape m j)).value u.succ = _
        simp [pull,ih m j (by omega) u]

def shift (m : ℕ) (s : List Bool) : Bus m × List Bool :=
  let x := draw m ⟨[],s⟩
  let y := rewind m x.2
  (x.1,false::y.src)

theorem shift_eq {m : ℕ} (i : Fin m) (j : ℕ) (h : i.val = j) :
    shift m (tape m j) = (hot i,tape m (j+1)) := by
  simp only [shift,(draw_spec m ⟨[],tape m j⟩).1,read_home]
  have same : (pull m (tape m j)).value = hot i := by
    funext u
    rw [marker m m j le_rfl,hot]
    simp [Fin.ext_iff,h]
  rw [same] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.pad_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.finish
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.pad_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.marker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.shift_eq
