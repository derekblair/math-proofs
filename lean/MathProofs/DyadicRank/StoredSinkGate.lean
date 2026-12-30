import MathProofs.DyadicRank.StoredSinkCursor

/-! A literal labels its destination once and fans the result out
to the three fields. A binary gate labels both operands as well.
This price is for forming the source word from a symbolic instruction. -/
noncomputable section
namespace DyadicRank.StoredSink
open Arena (Word narrow)
open Tape (Gate Code)
open StoredNumber (Reg width label labelFee)
open StoredSource (fields literal)
variable {n p k : ℕ} {I : Type}

def ports : Gate I → ℕ
  | .const _ => 1
  | .add _ _ | .mul _ _ => 3

def labels : Code I → ℕ
  | [] => 0
  | (_,g)::ps => ports g + labels ps

theorem labels_le (ps : Code I) : labels ps ≤ ps.length*3 := by
  induction ps with
  | nil => exact le_rfl
  | cons t ps ih =>
    obtain ⟨j,g⟩ := t
    have h : ports g ≤ 3 := by cases g <;> simp [ports]
    rw [labels,List.length_cons,Nat.succ_mul]
    omega

def field (j : Reg n p k) : Word (width n p k) × ℕ :=
  let a := label j
  (narrow (width n p k) a.1,a.2)

def pack (j : Reg n p k) (g : Gate (Reg n p k)) :
    Word (StoredSource.width (width n p k)) × ℕ :=
  let d := field j
  let binary := fun (t : Word 3) (x y : Reg n p k) =>
    let a := field x
    let b := field y
    (fields t d.1 a.1 b.1,d.2+a.2+b.2)
  match g with
  | .const z => (fields (literal z) d.1 d.1 d.1,d.2)
  | .add x y => binary ⟨3,by decide⟩ x y
  | .mul x y => binary ⟨4,by decide⟩ x y

theorem pack_eq (j : Reg n p k) (g : Gate (Reg n p k)) :
    pack j g = (StoredNumber.encode j g,ports g * labelFee n p k) := by
  have h (x : Reg n p k) : field x = (StoredNumber.word x,labelFee n p k) :=
    by simp only [field,StoredNumber.word,StoredNumber.label_eq]
  cases g <;> simp only [pack,h,StoredNumber.encode,ports,one_mul]
    <;> rw [show 3*labelFee n p k = labelFee n p k+labelFee n p k+labelFee n p k by ring]

end DyadicRank.StoredSink
