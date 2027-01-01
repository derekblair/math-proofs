import URMIndexQuery

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker Selector KeyBits.Canon
variable {w h n m : ℕ}

def dropCost (key : List Bool) := 3*TableTape.discardBits key 0+1

/-- Rows arrive in drain order. Stop requesting them on the first
hit. The corresponding operand is delivered on the fixed ports. -/
def locate : Entries w h n m → List Bool → ℕ → ℕ → Output (Operand w h n m) × ℕ
  | [], key, g, c => (⟨inactive w h n m,g⟩,c+1+dropCost key)
  | (k,x)::xs, key, g, c =>
    let t := inspectKey key k
    if t.1.value.1 then (⟨x,g+t.1.gates⟩,c+t.2+dropCost t.1.value.2)
    else locate xs t.1.value.2 (g+t.1.gates) (c+t.2)

def scanCost (key : List Bool) : Entries w h n m → ℕ
  | [] => 1
  | (k,_)::xs =>
    inspection key.length k.length +
      if (compareBits key k).value then 0 else scanCost key xs

theorem locate_eq (xs : Entries w h n m) (key : List Bool) (g c : ℕ) :
    locate xs key g c =
      let z := findBits key xs
      (⟨z.value,g+z.gates⟩,c+scanCost key xs+dropCost key) := by
  induction xs generalizing g c with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨k,x⟩ := z
    by_cases eq : (compareBits key k).value = true
    · simp only [locate,inspect_eq,findBits,scanCost,if_pos eq,add_zero]
    · simp only [locate,inspect_eq,findBits,scanCost,if_neg eq,ih,add_assoc,
        add_comm (compareBits key k).gates (findBits key xs).gates]

def lookup (key : List Bool) (xs : Entries w h n m) :=
  let a := TableTape.stageQuery key
  locate xs a.value 0 (2*a.traffic+a.control)

def rootCost (key : List Bool) (xs : Entries w h n m) :=
  11*key.length+3+scanCost key xs

theorem lookup_eq (key : List Bool) (xs : Entries w h n m) :
    lookup key xs = (findBits key xs,rootCost key xs) := by
  simp only [lookup,TableTape.stageQuery_eq,locate_eq,dropCost,
    TableTape.discardBits_eq,zero_add,rootCost]
  congr 1 <;> first | rfl | omega

theorem scan_le (key : List Bool) (xs : Entries w h n m) :
    scanCost key xs ≤ 7*extent xs + 1 := by
  induction xs with
  | nil => exact le_rfl
  | cons z xs ih =>
    obtain ⟨k,x⟩ := z
    have le := min_le_right key.length k.length
    rw [scanCost,extent,inspection]
    split <;> omega

theorem root_le (key : List Bool) (xs : Entries w h n m) :
    rootCost key xs ≤ 11*key.length+4+7*extent xs := by
  have h := scan_le key xs
  unfold rootCost
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.locate_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.lookup_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.scan_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.root_le
