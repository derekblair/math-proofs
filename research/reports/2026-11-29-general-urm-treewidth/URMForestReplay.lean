import URMForestRedirect
import URMSearchCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

abbrev SmallTree (v m : ℕ) := URMForestLift.Reduction.Tree (Fin m) (Fin v)
abbrev Steps (v m : ℕ) := List (Fin v × Option (Fin m))

def idle (z : Frame v m d) :=
  editFrame z (nameCommand d (none : Option (Fin v))) (nameCommand d (none : Option (Fin m)))

def updateFrame (z : Frame v m d) (x : Fin v) (i : Option (Fin m)) :=
  editFrame z (nameCommand d (some x)) (nameCommand d i)

theorem idle_value (z : Frame v m d) : (idle z).value = z := by
  cases z
  simp only [idle,editFrame,clearNames_none]
  <;> simp only [nameCommand,redirect_off]

theorem update_alone (t : SmallTree v m) (hv : v < 2^d)
    (x : Fin v) (h : ¬ (incident t x).Nonempty) :
    (updateFrame (frameOf d t) x none).value = frameOf d (isolate t x h) := by
  simp only [updateFrame,editFrame,frameOf,clearNames_some t.vertices hv,clearNames_none]
  simp only [nameCommand,redirect_off] <;> rfl

theorem update_step (t : SmallTree v m) (hv : v < 2^d) (hm : m < 2^d)
    (x y : Fin v) (i : Fin m) (hi : i ∈ t.edges)
    (pair : t.ends i = (x,y) ∨ t.ends i = (y,x)) :
    (updateFrame (frameOf d t) x (some i)).value = frameOf d (contract t i hi x y pair) := by
  have opp := otherEnd_spec t.ends hv hm (maskBits t.edges) i x y pair
  have ports : (fun q => (redirect true (digits d x.val) (digits d y.val)
        (endWords d t.ends q)).value) = endWords d (contract t i hi x y pair).ends := by
    funext q
    rw [endWords,redirect_on hv]
    rcases q with ⟨j,b⟩
    cases b <;> rfl
  simp only [updateFrame,editFrame,frameOf,clearNames_some t.vertices hv,
    clearNames_some t.edges hm]
  change Frame.mk (maskBits (t.vertices.erase x)) (maskBits (t.edges.erase i))
    (fun q => (redirect true (digits d x.val)
    (otherEnd (endWords d t.ends) (clearNames (maskBits t.edges)
      (nameCommand d (some i))).value.1 (digits d x.val)).value
    (endWords d t.ends q)).value) = _
  rw [opp,ports] <;> rfl

/-- The log is supplied by the choice procedure. There is no early
termination of the update circuit and no direct read at a chosen name. -/
def replaySteps : ℕ → Steps v m → Frame v m d → Output (Frame v m d)
  | 0, _, z => ⟨z,0⟩
  | k+1, [], z =>
    let a := idle z
    let b := replaySteps k [] a.value
    ⟨b.value,b.gates+a.gates⟩
  | k+1, (x,i)::l, z =>
    let a := updateFrame z x i
    let b := replaySteps k l a.value
    ⟨b.value,b.gates+a.gates⟩

theorem replaySteps_gates (k : ℕ) (l : Steps v m) (z : Frame v m d) :
    (replaySteps k l z).gates = k*editPrice v m d := by
  induction k generalizing l z with
  | zero => simp [replaySteps]
  | succ k ih =>
    cases l with
    | nil => simp only [replaySteps,ih,idle,editFrame_gates,Nat.succ_mul]
    | cons a l =>
      obtain ⟨x,i⟩ := a
      simp only [replaySteps,ih,updateFrame,editFrame_gates,Nat.succ_mul]

theorem replaySteps_empty (k : ℕ) (z : Frame v m d) : (replaySteps k [] z).value = z := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [replaySteps,idle_value,ih]

variable {w : Fin m → Weight} {T : Finset (Fin v)} {g t : SmallTree v m} {l : Steps v m}

theorem replaySteps_value (hv : v < 2^d) (hm : m < 2^d) (tr : Trace w T g l t)
    (k : ℕ) (len : l.length ≤ k) :
    (replaySteps k l (frameOf d g)).value = frameOf d t := by
  induction tr generalizing k with
  | stop => exact replaySteps_empty k _
  | @alone a x l r _ _ h _ ih =>
    cases k with
    | zero => simp at len
    | succ k =>
      rw [List.length_cons] at len
      simp only [replaySteps,update_alone a hv x h,ih k (Nat.le_of_succ_le_succ len)]
  | @step a x y i l r _ _ _ _ hi pair _ ih =>
    cases k with
    | zero => simp at len
    | succ k =>
      rw [List.length_cons] at len
      simp only [replaySteps,update_step a hv hm x y i hi pair,ih k (Nat.le_of_succ_le_succ len)]

theorem replaySteps_trace (hv : v < 2^d) (hm : m < 2^d) (tr : Trace w T g l t) :
    (replaySteps v l (frameOf d g)).value = frameOf d t := by
  apply replaySteps_value hv hm tr
  have len := tr.log_card
  have cap := mask_size g.vertices
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.idle_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.update_alone
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.update_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.replaySteps_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.replaySteps_empty
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.replaySteps_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.replaySteps_trace
