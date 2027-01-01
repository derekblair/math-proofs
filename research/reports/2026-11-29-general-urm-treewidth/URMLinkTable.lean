import URMLinkJobs

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open KeyBits KeyBits.Canon Assembly Selector

abbrev Entries (w h n m : ℕ) := List (List Bool × Operand w h n m)

structure Pool (w h n m : ℕ) where
  buf : Buffer w h n m
  rows : Entries w h n m

variable {V : Type} {h w n m : ℕ}

def store (h n : ℕ) (p : BitField (Sym2 V) w) (xs : Table (List Bool) V m) :
    Entries w h n m :=
  xs.map fun z => (z.1,absolute h n p z.2)

def pack (h : ℕ) (p : BitField (Sym2 V) w) (a : Batch (List Bool) V n m) :
    Pool w h n m := ⟨snapshot h p a.book,store h n p a.rows⟩

/-- Scan until the first hit. A miss appends the original absolute
reference. A hit writes one instruction and stores the old clock. -/
def placeBits (s : Buffer w h n m) (k : List Bool) (x : Operand w h n m) :
    Entries w h n m → Output (Pool w h n m)
  | [] => ⟨⟨s,[(k,x)]⟩,0⟩
  | (j,y)::tail =>
    let a := compareBits k j
    if a.value then
      let z := appendOp s false true x y
      ⟨⟨z.1,(j,z.2)::tail⟩,a.gates⟩
    else
      let z := placeBits s k x tail
      ⟨⟨z.value.buf,(j,y)::z.value.rows⟩,z.gates+a.gates⟩

theorem insert_length (s : Book V n m) (k : List Bool) (x : Source V m)
    (xs : Table (List Bool) V m) :
    s.length ≤ (insertBits s k x xs).value.book.length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    obtain ⟨j,y⟩ := a
    by_cases eq : (compareBits k j).value = true
    · simp only [insertBits,if_pos eq]; exact Nat.le_succ _
    · simp only [insertBits,if_neg eq]; exact ih

theorem place_spec (p : BitField (Sym2 V) w) (s : Book V n m)
    (k : List Bool) (x : Source V m) (xs : Table (List Bool) V m)
    (fit : (insertBits s k x xs).value.book.length < 2^h) :
    placeBits (snapshot h p s) k (absolute h n p x) (store h n p xs) =
      ⟨pack h p (insertBits s k x xs).value,(insertBits s k x xs).gates⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨j,y⟩ := a
    have cons : store h n p ((j,y)::xs) = (j,absolute h n p y)::store h n p xs := rfl
    rw [cons,placeBits]
    by_cases eq : (compareBits k j).value = true
    · simp only [insertBits,if_pos eq] at fit ⊢
      change s.length+1 < 2^h at fit
      rw [append_alt p s fit x y]
      <;> rfl
    · simp only [insertBits,if_neg eq] at fit ⊢
      rw [ih fit]
      <;> rfl

def findBits (k : List Bool) : Entries w h n m → Output (Operand w h n m)
  | [] => ⟨inactive w h n m,0⟩
  | (j,x)::xs =>
    let a := compareBits k j
    if a.value then ⟨x,a.gates⟩ else
      let z := findBits k xs
      ⟨z.value,z.gates+a.gates⟩

theorem find_spec (h n : ℕ) (p : BitField (Sym2 V) w)
    (k : List Bool) (xs : Table (List Bool) V m) :
    findBits k (store h n p xs) =
      ⟨absolute h n p (fetchBits k xs).value,(fetchBits k xs).gates⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨j,y⟩ := a
    have cons : store h n p ((j,y)::xs) = (j,absolute h n p y)::store h n p xs := rfl
    by_cases eq : (compareBits k j).value = true
    · simp only [cons,findBits,fetchBits,if_pos eq]
    · simp only [cons,findBits,fetchBits,if_neg eq,ih]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.insert_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.place_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.find_spec
