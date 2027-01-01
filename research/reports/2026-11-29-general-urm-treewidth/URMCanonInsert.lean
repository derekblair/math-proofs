import URMCanonKey
import URMKeyBitsGather

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
open Assembly Routing
variable {b n m : ℕ} {V : Type}

def stored (xs : Table (State b) V m) : Table (List Bool) V m :=
  xs.map fun p => (encodeKey p.1,p.2)

def storedBatch (a : Batch (State b) V n m) : Batch (List Bool) V n m :=
  ⟨a.book,stored a.rows,a.tests⟩

def compareBits (x y : List Bool) : Output Bool :=
  let z := different x y
  ⟨Bool.xor z.value true,z.gates+1⟩

/-- Only bit strings and sources are stored in the table. On a hit
write the competition at the current instruction number. -/
def insertBits (s : Book V n m) (k : List Bool) (x : Source V m) :
    Table (List Bool) V m → Output (Batch (List Bool) V n m)
  | [] => ⟨⟨s,[(k,x)],0⟩,0⟩
  | (j,y)::tail =>
    let a := compareBits k j
    if a.value then
      let op := Op.alt (link n s.length x) (link n s.length y)
      ⟨⟨s.write op,(j,.reg s.length)::tail,1⟩,a.gates⟩
    else
      let z := insertBits s k x tail
      ⟨⟨z.value.book,(j,y)::z.value.rows,z.value.tests+1⟩,z.gates+a.gates⟩

theorem insertBits_spec (s : Book V n m) (k : State b) (x : Source V m)
    (xs : Table (State b) V m) :
    insertBits s (encodeKey k) x (stored xs) =
      ⟨storedBatch (putRef s k x xs),scanGates k (xs.map Prod.fst)⟩ := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j,y⟩ := p
    have cmp : compareBits (encodeKey k) (encodeKey j) = equalKey k j := rfl
    have cons : stored ((j,y)::ps) = (encodeKey j,y)::stored ps := rfl
    rw [cons,insertBits,putRef,List.map_cons,scanGates]
    by_cases h : k = j
    · simp only [cmp,equalKey_iff,if_pos h] <;> rfl
    · simp only [cmp,equalKey_iff,if_neg h,ih] <;> rfl

def fetchBits (k : List Bool) : Table (List Bool) V m → Output (Source V m)
  | [] => ⟨.off,0⟩
  | (j,x)::xs =>
    let a := compareBits k j
    if a.value then ⟨x,a.gates⟩ else
      let z := fetchBits k xs
      ⟨z.value,z.gates+a.gates⟩

theorem fetchBits_spec (k : State b) (xs : Table (State b) V m) :
    fetchBits (encodeKey k) (stored xs) = lookupRoot k xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j,y⟩ := p
    have cmp : compareBits (encodeKey k) (encodeKey j) = equalKey k j := rfl
    have cons : stored ((j,y)::ps) = (encodeKey j,y)::stored ps := rfl
    simp only [cons,fetchBits,lookupRoot,cmp,ih]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.insertBits_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.fetchBits_spec
