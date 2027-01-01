import MathProofs.DyadicRank.StoredNetPort

/-! Relocate a simple file once before entering the recursion.
A literal has just one address. A binary gate has three. -/
noncomputable section
namespace DyadicRank.StoredNet
open Tape (Code Gate)
open Tape.Formula (File)
open StoredNumber (Reg)
open StoredPad (port space)
open StoredBuild.Block (moveGate move)
variable {m p k : ℕ}

def operands (I : Type) (h : ℕ) :
    Gate (Reg m p k) → Gate (File I (space m p k h)) × ℕ
  | .const z => (.const z,0)
  | .add x y =>
    let a := target I h x
    let b := target I h y
    (.add a.1 b.1,a.2+b.2)
  | .mul x y =>
    let a := target I h x
    let b := target I h y
    (.mul a.1 b.1,a.2+b.2)

theorem operands_spec (I : Type) (h : ℕ) (g : Gate (Reg m p k)) :
    (operands I h g).1 = moveGate (port I (space m p k h)) g ∧
    (operands I h g).2 ≤ 2*portFee m p k := by
  cases g <;> simp [operands,moveGate,target_eq,two_mul]

def relocate (I : Type) (h : ℕ) :
    Code (Reg m p k) → Code (File I (space m p k h)) × ℕ
  | [] => ([],0)
  | (j,g)::xs =>
    let a := target I h j
    let b := operands I h g
    let c := relocate I h xs
    ((a.1,b.1)::c.1,a.2+b.2+c.2)

theorem relocate_spec (I : Type) (h : ℕ) (xs : Code (Reg m p k)) :
    (relocate I h xs).1 = move (port I (space m p k h)) xs ∧
    (relocate I h xs).2 ≤ xs.length*(3*portFee m p k) := by
  induction xs with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons t xs ih =>
    obtain ⟨j,g⟩ := t
    obtain ⟨he,hc⟩ := operands_spec I h g
    simp only [relocate,target_eq,he,ih.1,List.length_cons,Nat.succ_mul xs.length]
    exact ⟨rfl,by have := ih.2; omega⟩

end DyadicRank.StoredNet
