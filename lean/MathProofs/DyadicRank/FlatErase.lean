import MathProofs.DyadicRank.FlatBoot

/-! Physical fill with an A-bit cursor. After the directory, pass
the actual returned cursor to the loop for the payload. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth advance advance_spec)
open Arena (Word narrow narrow_ok)
open Slab (Bank)
variable {A k m c n : ℕ}

def erase (A k : ℕ) (b : Bank) : ℕ → (Bank × Word A) × ℕ × ℕ
  | 0 => ((b,narrow A k),0,0)
  | i+1 =>
    let t := erase A k b i
    let j := t.1.2.val
    let u := advance A j 1
    ((t.1.1.setIfInBounds j (narrow 1 0),u.1),t.2.1+1,t.2.2+u.2)

theorem erase_eq (b : Bank) (hs : k+n < 2^A) :
    erase A k b n = (((clear k b n).1,narrow A (k+n)),(clear k b n).2,n*A) := by
  induction n with
  | zero => simp only [erase,clear,Nat.zero_mul,Nat.add_zero]
  | succ n ih =>
    have hk : k+n < 2^A := by omega
    have hu := (advance_spec (show k+n+1 < 2^A by omega)).1
    simp only [erase,clear,ih hk,narrow_ok _ _ hk,hu,Nat.succ_mul,Nat.add_assoc]

def prepare (A k m c : ℕ) (b : Bank) : (Option (Word A) × Bank) × ℕ × ℕ :=
  let r := reserve A k m c
  match r.1 with
  | none => ((none,b),0,r.2)
  | some _ =>
    let t := erase A k b (m*cursorWidth c)
    let u := erase A t.1.2.val t.1.1 c
    ((some u.1.2,u.1.1),t.2.1+u.2.1,r.2+(t.2.2+u.2.2))

theorem prepare_eq (A k m c : ℕ) (b : Bank) :
    let t := init A k m c b
    prepare A k m c b = (t.1,t.2.1,t.2.2+t.2.1*A) := by
  have hp (j z : ℕ) (v : Bank) : (clear j v z).2 = z := by
    induction z with
    | zero => rfl
    | succ z ih => exact congrArg Nat.succ ih
  by_cases hs : k+m*cursorWidth c+c < 2^A
  · have hk : k+m*cursorWidth c < 2^A := by omega
    simp only [prepare,init,reserve_eq,ite_eq_left hs,erase_eq b hk,narrow_ok _ _ hk,
      erase_eq (clear k b (m*cursorWidth c)).1 hs,wipe,base,hp,Nat.add_mul]
  · simp only [prepare,init,reserve_eq,ite_eq_right hs,Nat.zero_mul,Nat.add_zero]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
