import URMHeadMux

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
/-- Two separate stacks for the source and its image. The map sees
the end test on the tail, so it can also emit a single high bit.
Copy and initialization use projections or constants. A caller
using a nontrivial map also charges its gates. -/
structure Copies where
  kept : List Bool
  made : List Bool
  extra : ℕ

def branch (f : Bool → Bool → Bool) :
    List Bool → List Bool → List Bool → ℕ → Copies
  | [], l, r, p => ⟨l,r,p+1⟩
  | x::xs, l, r, p => branch f xs (x::l) (f xs.isEmpty x::r) (p+8)

def image (f : Bool → Bool → Bool) : List Bool → List Bool
  | [] => []
  | x::xs => f xs.isEmpty x :: image f xs

theorem branch_eq (f : Bool → Bool → Bool) (xs l r : List Bool) (p : ℕ) :
    branch f xs l r p =
      ⟨xs.reverse ++ l,(image f xs).reverse ++ r,p+8*xs.length+1⟩ := by
  induction xs generalizing l r p with
  | nil => rfl
  | cons x xs ih =>
    simp only [branch,image,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons]
    congr 1 <;> omega

theorem image_length (f : Bool → Bool → Bool) (xs : List Bool) :
    (image f xs).length = xs.length := by
  induction xs <;> simp [image,*]

def fork (f : Bool → Bool → Bool) (xs : List Bool) : Copies :=
  let a := branch f xs [] [] 0
  let l := HeadTape.restore a.kept [] a.extra
  let r := HeadTape.restore a.made [] l.2
  ⟨l.1,r.1,r.2⟩

def forkFee (d : ℕ) := 18*d+3

theorem fork_eq (f : Bool → Bool → Bool) (xs : List Bool) :
    fork f xs = ⟨xs,image f xs,forkFee xs.length⟩ := by
  simp only [fork,branch_eq,HeadTape.restore_eq,List.append_nil,List.reverse_reverse,
    List.length_reverse,image_length,forkFee]
  congr 1 <;> omega

def duplicate := fork (fun _ x => x)

theorem duplicate_eq (xs : List Bool) :
    duplicate xs = ⟨xs,xs,forkFee xs.length⟩ := by
  have h : image (fun _ x => x) xs = xs := by
    induction xs <;> simp [image,*]
  rw [duplicate,fork_eq,h]

/-- The final release has its own stop test, including for an empty word. -/
def dropWord : List Bool → ℕ → ℕ
  | [], p => p+1
  | _::xs, p => dropWord xs (p+3)

theorem dropWord_eq (xs : List Bool) (p : ℕ) :
    dropWord xs p = p+3*xs.length+1 := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => rw [dropWord,ih,List.length_cons]; omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.branch_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.image_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.fork_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.duplicate_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.dropWord_eq
