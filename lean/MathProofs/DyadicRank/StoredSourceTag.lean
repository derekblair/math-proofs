import MathProofs.DyadicRank.StoredStageStream

/-! The source has three tag bits and three register addresses.
It can be written before choosing the prime. Expanding a binary
gate copies its addresses intact, without resolving the registers. -/
noncomputable section
namespace DyadicRank.StoredSource
open Arena (Word narrow)
open Tape (Gate)
open Tape.Ram (Record addrBits address instruction Simple)
open Radix.PrimeTape (concatWord splitWord split_concat)
variable {I : Type} [Fintype I] {a b : ℕ}

def width (a : ℕ) := 3+a+a+a

def fields (t : Word 3) (j x y : Word a) : Word (width a) :=
  concatWord (concatWord (concatWord t j) x) y

def literal (z : ℤ) : Word 3 :=
  if z = 0 then ⟨0,by decide⟩ else if z = 1 then ⟨1,by decide⟩ else ⟨2,by decide⟩

def encode (j : I) : Gate I → Word (width (addrBits I))
  | .const z => fields (literal z) (address j) (address j) (address j)
  | .add x y => fields ⟨3,by decide⟩ (address j) (address x) (address y)
  | .mul x y => fields ⟨4,by decide⟩ (address j) (address x) (address y)

def endWord (a : ℕ) := fields ⟨5,by decide⟩ (narrow a 0) (narrow a 0) (narrow a 0)

def expand (I : Type) [Fintype I] (neg : Word b) (v : Word (width (addrBits I))) :
    Option (Record I b) :=
  let a := addrBits I
  let r := splitWord (3+a+a) a v
  let l := splitWord (3+a) a r.1
  let d := splitWord 3 a l.1
  let z := narrow b 0
  match d.1.val with
  | 0 => some ⟨⟨0,by decide⟩,d.2,l.2,r.2,z,z⟩
  | 1 => some ⟨⟨0,by decide⟩,d.2,l.2,r.2,narrow b 1,z⟩
  | 2 => some ⟨⟨0,by decide⟩,d.2,l.2,r.2,neg,z⟩
  | 3 => some ⟨⟨1,by decide⟩,d.2,l.2,r.2,z,z⟩
  | 4 => some ⟨⟨2,by decide⟩,d.2,l.2,r.2,z,z⟩
  | _ => none

theorem expand_end (I : Type) [Fintype I] (neg : Word b) :
    expand I neg (endWord (addrBits I)) = none := by
  simp only [expand,endWord,fields,split_concat] <;> rfl

theorem expand_gate (neg : Word b) (j : I) (g : Gate I) (h : Simple g) :
    expand I neg (encode j g) = some (instruction neg j g) := by
  cases g with
  | const z =>
    change z = 0 ∨ z = 1 ∨ z = -1 at h
    rcases h with rfl | rfl | rfl <;>
      simp only [expand,encode,fields,split_concat] <;> rfl
  | add x y => simp only [expand,encode,fields,split_concat] <;> rfl
  | mul x y => simp only [expand,encode,fields,split_concat] <;> rfl

end DyadicRank.StoredSource
