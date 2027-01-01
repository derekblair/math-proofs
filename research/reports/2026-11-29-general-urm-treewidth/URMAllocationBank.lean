import URMProducerBudget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
open KeyBits.Canon Finset
open Routing (hot)

/-- One live bit and one vertex word per slot. In particular the
all-zero word is available to the first vertex. -/
abbrev Bank (b d : ℕ) := Fin b → Bool × Bus d

variable {b d : ℕ}

def blank (b d : ℕ) : Bank b d := fun _ => (false,zero d)

def matchesWord (r : Bank b d) (x : Bus d) (i : Fin b) : Output Bool :=
  let z := checkField (inferInstance : LinearOrder (Fin d)) (r i).2 x
  ⟨(r i).1 && z.value,z.gates+1⟩

theorem matches_iff (r : Bank b d) (x : Bus d) (i : Fin b) :
    (matchesWord r x i).value = true ↔ (r i).1 = true ∧ (r i).2 = x := by
  simp only [matchesWord,Bool.and_eq_true,checkField_iff,funext_iff]

def unused (r : Bank b d) (i : Fin b) : Output Bool :=
  ⟨Bool.xor (r i).1 true,1⟩

theorem unused_iff (r : Bank b d) (i : Fin b) :
    (unused r i).value = true ↔ (r i).1 ≠ true := by
  change Bool.xor (r i).1 true = true ↔ (r i).1 ≠ true
  cases (r i).1 <;> decide

/-- Scan every slot. The smallest successful index wins, and an
unsuccessful scan gives the all-zero bus. -/
def seek (test : Fin b → Output Bool) :=
  chooseBits test hot (univ.sort (· ≤ ·))

theorem seek_first (test : Fin b → Output Bool) (i : Fin b)
    (yes : (test i).value = true) (least : ∀ j, (test j).value = true → i ≤ j) :
    (seek test).value = hot i :=
  chooseBits_min test hot _ i (pairwise_sort univ (· ≤ ·)) (by simp) yes least

def findPrice (b d : ℕ) := b*(d*2+2+3*b)
def freePrice (b : ℕ) := b*(1+3*b)

theorem find_gates (r : Bank b d) (x : Bus d) :
    (seek (matchesWord r x)).gates = findPrice b d := by
  have step (i : Fin b) : (matchesWord r x i).gates = d*2+2 := by
    simp only [matchesWord,checkField_gates,Fintype.card_fin] <;> rfl
  rw [seek,chooseBits_gates _ _ _ step]
  simp [findPrice]

theorem free_gates (r : Bank b d) :
    (seek (unused r)).gates = freePrice b := by
  have step (i : Fin b) : (unused r i).gates = 1 := rfl
  rw [seek,chooseBits_gates _ _ _ step]
  simp [freePrice]

def switchWord (a : Bool) (x y : Bool × Bus d) : Output (Bool × Bus d) :=
  let z := selectBus d a x.2 y.2
  ⟨(Bool.xor y.1 (a && Bool.xor x.1 y.1),z.value),3+z.gates⟩

theorem switch_value (a : Bool) (x y : Bool × Bus d) :
    (switchWord a x y).value = if a then x else y := by
  obtain ⟨u,x⟩ := x
  obtain ⟨v,y⟩ := y
  simp only [switchWord,selectBus_spec]
  cases a <;> cases u <;> cases v <;> rfl

/-- Broadcast the new contents. The one-hot output of the search
drives the switches directly, with no integer address decoder. -/
def storeWord (r : Bank b d) (a : Bus b) (x : Bool × Bus d) : Output (Bank b d) :=
  let z := fun i => switchWord (a i) x (r i)
  ⟨fun i => (z i).value,∑ i, (z i).gates⟩

theorem store_at (r : Bank b d) (i : Fin b) (x : Bool × Bus d) (j : Fin b) :
    (storeWord r (hot i) x).value j = if j = i then x else r j := by
  simp only [storeWord,switch_value,hot,decide_eq_true_eq]

def storePrice (b d : ℕ) := b*(3+3*d)

theorem store_gates (r : Bank b d) (a : Bus b) (x : Bool × Bus d) :
    (storeWord r a x).gates = storePrice b d := by
  simp [storeWord,switchWord,selectBus,storePrice]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.matches_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.unused_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.seek_first
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.find_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.free_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.switch_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.store_at
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.store_gates
