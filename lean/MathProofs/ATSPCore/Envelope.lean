import MathProofs.ATSPCore.PricePair

/-! A compositional bound for depth-first minimum computations. Only
time scales with the multiplicity. Frames and child storage add. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def FitsRun (r : Run (Scalar b)) (z : Option ℤ) (w p : ℕ) :=
  Models r z (w*p) p

variable {r : Run (Scalar b)} {z : Option ℤ}

lemma factor (pos : 1 ≤ w) (d : ℕ) : d ≤ w*d :=
  le_mul_of_one_le_left (Nat.zero_le _) pos

lemma FitsRun.lift (h : FitsRun r z w p) (hw : w ≤ t) (hp : p ≤ q) :
    FitsRun r z t q := Models.mono h (Nat.mul_le_mul hw hp) hp

lemma FitsRun.pay (h : FitsRun r z w p) (pos : 1 ≤ w) (d : ℕ) :
    FitsRun (Run.pre d d r) z w (d+p) := by
  apply (Models.pre h d d).mono _ le_rfl
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (factor pos d) _

lemma miss (b : ℕ) (pos : 1 ≤ w) (h : b+2 ≤ p) :
    FitsRun (literal b none) none w p :=
  (missing_ok b).mono (h.trans (factor pos _)) h

lemma unit_le (b : ℕ) : b+2 ≤ unitCost b := by unfold unitCost; omega

def scanCost (m b : ℕ) := (m+1)*unitCost b

lemma scanFloor (m b : ℕ) : unitCost b ≤ scanCost m b := factor (by omega) _

theorem scan_bound (c : Arithmetic b) (S : Finset X) (f : X → Run (Scalar b))
    (g : X → Option ℤ) (size : S.card ≤ m) (pos : 1 ≤ w)
    (h : ∀ x ∈ S, FitsRun (f x) (g x) w p) :
    FitsRun (fold c S.toList f) (Word.best S g) w (scanCost m b + m*p + p) := by
  have a := Nat.mul_le_mul_right (unitCost b) (Nat.succ_le_succ size)
  change _ ≤ scanCost m b at a
  apply (fold_bound c S f g h).mono
  · rw [Nat.mul_add,Nat.mul_add]
    have le := Nat.mul_le_mul_right (w*p) size
    rw [mul_left_comm m w p] at le
    exact (Nat.add_le_add (a.trans (factor pos _)) le).trans (Nat.le_add_right ..)
  exact Nat.add_le_add_right (a.trans (Nat.le_add_right ..)) _

end ATSPCore.Meter
