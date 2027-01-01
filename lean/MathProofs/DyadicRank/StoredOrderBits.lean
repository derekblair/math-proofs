import MathProofs.DyadicRank.MomentStreamInput

/-! Validate the decoded order using one bit per vertex. Compute a
single address per visit and reuse it for the test and the mark.
The mark is unconditional, including on a repeated vertex. -/
noncomputable section
namespace DyadicRank.StoredOrder
open Arena (Word)
open Batch (bits)
open MomentStream (price)
open MomentPacked.Cursor (pull push pull_eq push_eq)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr addAddr addAddr_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window load store_spec)
variable {A k n : ℕ} {a : Bank}

def off : Word 1 := ⟨0,by decide⟩
def onBit : Word 1 := ⟨1,by decide⟩

def resetFee (A w : ℕ) := 3*A+2+w+2
def markFee (A w : ℕ) := 5*A+4+w+4

def clear (A k w : ℕ) : ℕ → Bank → Bank × ℕ
  | 0, a => (a,1)
  | i+1, a =>
    let t := addAddr (addr A k) (addr A i)
    let z := push 1 t.1 off a
    let b := clear A k w i z.1
    (b.1,t.2+price A z+w+2+b.2)

theorem clear_spec (w : ℕ) (hd : k+n ≤ a.size) (ha : k+n < 2^A) :
    let z := clear A k w n a
    Window k (k+n) a z.1 ∧ (∀ i < n, load 1 (k+i) z.1 = off) ∧
      z.2 = n*resetFee A w + 1 := by
  induction n generalizing a with
  | zero => exact ⟨Window.refl _ _ _,by simp,by simp [clear]⟩
  | succ i ih =>
    have hi : k+i+1 < 2^A := by omega
    obtain ⟨hw,hb⟩ := store_spec (a := a) (k := k+i) off (by omega)
    obtain ⟨ht,hz,hc⟩ := ih (by rw [hw.size]; omega) (by omega)
    simp only [clear,addAddr_eq,push_eq off a hi]
    refine ⟨(hw.widen (by omega) (by omega)).trans (ht.widen le_rfl (by omega)),?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
      · exact (ht.read (Or.inr le_rfl)).trans hb
      · exact hz j h
    · rw [hc,Nat.succ_mul i]
      unfold price resetFee
      dsimp only
      omega

def mark (A k : ℕ) (x : Fin n) (a : Bank) : Bool × Bank × ℕ :=
  let t := addAddr (addr A k) (addr A x.val)
  let u := pull 1 t.1 a
  let z := push 1 t.1 onBit a
  (decide (u.1 = off),z.1,t.2+price A u+price A z+bits n+4)

def free (k : ℕ) (a : Bank) (x : Fin n) := load 1 (k+x.val) a = off

theorem mark_spec (x : Fin n) (hd : k+n ≤ a.size) (ha : k+n < 2^A) :
    let z := mark A k x a
    (z.1 = true ↔ free k a x) ∧ Window k (k+n) a z.2.1 ∧
      (∀ y : Fin n, free k z.2.1 y ↔ y ≠ x ∧ free k a y) ∧ z.2.2 = markFee A (bits n) := by
  have hi : k+x.val+1 < 2^A := by omega
  obtain ⟨hw,hb⟩ := store_spec (a := a) (k := k+x.val) onBit (by omega)
  simp only [mark,addAddr_eq,pull_eq a hi,push_eq onBit a hi,decide_eq_true_eq,free]
  refine ⟨trivial,hw.widen (by omega) (by omega),?_,?_⟩
  · intro y
    by_cases eq : y = x
    · subst y
      simp only [hb,ne_eq,not_true_eq_false,false_and]
      decide
    · have hn : y.val ≠ x.val := fun h => eq (Fin.ext h)
      rw [hw.read (by omega : k+y.val+1 ≤ k+x.val ∨ k+x.val+1 ≤ k+y.val)]
      exact (and_iff_right eq).symm
  · unfold price markFee
    dsimp only
    omega

end DyadicRank.StoredOrder
