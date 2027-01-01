import MathProofs.DyadicRank.StoredNumberAdjoint

/-! Build the actual source word directly from a logical instruction.
Three label computations per gate cover even distinct operands.
The semantic permutation appears only in the simulation theorem. -/
noncomputable section
namespace DyadicRank.StoredNumber
open Arena (Word)
open Batch (bits)
open Tape (Gate Code)
open StoredSource (fields literal push endWord)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p k : ℕ}

def encode (j : Reg n p k) : Gate (Reg n p k) → Word (StoredSource.width (width n p k))
  | .const z => fields (literal z) (word j) (word j) (word j)
  | .add x y => fields ⟨3,by decide⟩ (word j) (word x) (word y)
  | .mul x y => fields ⟨4,by decide⟩ (word j) (word x) (word y)

theorem encode_eq (j : Reg n p k) (g : Gate (Reg n p k)) :
    encode j g = StoredSource.encode (perm n p k j) (gate (perm n p k) g) := by
  cases g <;> simp only [encode,StoredSource.encode,gate,address_eq]

def save (A l m : ℕ) : Code (Reg n p k) → Word (bits m) → Bank → Bank × ℕ
  | [], i, d =>
    let u := push A l m i (endWord (width n p k)) d
    (u.1,u.2.2)
  | (j,g)::ps, i, d =>
    let u := push A l m i (encode j g) d
    let v := save A l m ps u.2.1 u.1
    (v.1,u.2.2+v.2+3*labelFee n p k)

theorem save_eq (A l m : ℕ) (ps : Code (Reg n p k)) (i : Word (bits m)) (d : Bank) :
    let u := save A l m ps i d
    let v := StoredSource.save A l m (code (perm n p k) ps) i d
    u.1 = v.1 ∧ u.2 = v.2+ps.length*(3*labelFee n p k) := by
  induction ps generalizing i d with
  | nil => simp [save,code,StoredSource.save,width]
  | cons t ps ih =>
    obtain ⟨j,g⟩ := t
    let e := perm n p k
    let u := push A l m i (StoredSource.encode (e j) (gate e g)) d
    obtain ⟨he,hc⟩ := ih u.2.1 u.1
    have h : code e ((j,g)::ps) = (e j,gate e g)::code e ps := rfl
    dsimp only
    rw [save,h,StoredSource.save,encode_eq,List.length_cons]
    refine ⟨he,?_⟩
    change u.2.2+(save A l m ps u.2.1 u.1).2+3*labelFee n p k =
      u.2.2+(StoredSource.save A l m (code e ps) u.2.1 u.1).2+(ps.length+1)*(3*labelFee n p k)
    rw [hc,Nat.succ_mul ps.length]
    ac_rfl

end DyadicRank.StoredNumber
