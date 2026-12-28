import URMShuttleListed
import URMSieveReuse

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
open Forest.Stream.Returns (Head putBit getBit)

open Spindle (cells)

def after (o : Mode) : ℕ → Frame → Frame
  | 0, s => s
  | j+1, s =>
    match step o s with
    | none => s
    | some (_,v) => after o j v

theorem after_listed (o : Mode) (j : ℕ) (s : Frame) (ok : listed s.pc) :
    listed (after o j s).pc := by
  induction j generalizing s with
  | zero => exact ok
  | succ j ih =>
    cases e : step o s with
    | none => simpa only [after,e] using ok
    | some pair =>
      obtain ⟨p,v⟩ := pair
      simp only [after,e]
      exact ih v (step_listed e ok)

theorem finite_control :
    ∃ cs : List Point, cs.length = 1070 ∧
      ∀ (o : Mode) (l r : Head) (k : List Bool) (c : Bool) (j : ℕ),
        (after o j (start l r k c)).pc ∈ cs :=
  ⟨catalog,catalog_size,fun o l r k c j =>
    listed_mem (after_listed o j (start l r k c) True.intro)⟩

def size (s : Frame) := cells s.left+cells s.right+cells s.temp

theorem grows {o : Mode} {s v : Frame} {p : ℕ} (go : step o s = some (p,v)) :
    size s ≤ size v := by
  obtain ⟨pc,⟨l,f⟩,⟨r,g⟩,⟨t,h⟩⟩ := s
  cases pc with
  | done => cases go
  | read =>
    cases l <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [size,cells,List.length_cons] <;> omega
  | right =>
    cases r <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [size,cells,List.length_cons] <;> omega
  | deliver =>
    cases t <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [size,cells,List.length_cons] <;> omega
  | selectOp | give =>
    simp only [step] at go
    cases go
    simp only [size,cells,putBit,List.length_cons,List.length_tail] <;> omega
  | applyGate a =>
    cases a <;> simp only [step] at go <;> cases go <;>
      simp only [size,cells,putBit,List.length_cons,List.length_tail] <;> omega

theorem Path.peak {o : Mode} {s v : Frame} {j p : ℕ} (tr : Path o s j p v)
    (halt : step o v = none) (i : ℕ) : size (after o i s) ≤ size v := by
  revert i
  revert halt
  induction tr with
  | nil =>
    intro halt i
    cases i <;> simp only [after,halt,le_refl]
  | cons go _ ih =>
    intro halt i
    cases i with
    | zero => exact (grows go).trans (ih halt 0)
    | succ i => simp only [after,go]; exact ih halt i

/-- Physical bound between elementary actions. The final frame
already contains every cell ever occupied during this pass. -/
theorem room (o : Mode) (l r : Head) (k : List Bool) (c : Bool) (i : ℕ) :
    size (after o i (start l r k c)) ≤ cells l+cells r+max k.length l.live.length := by
  have h := Sieve.room o l r k c (2*l.live.length+2)
  rw [SerialPair.pair_path] at h
  exact ((pair_path o l r k c).peak rfl i).trans h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.after_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.finite_control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.grows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.Path.peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.room
