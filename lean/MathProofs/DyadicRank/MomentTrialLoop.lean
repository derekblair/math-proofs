import MathProofs.DyadicRank.MomentTrialRead
import MathProofs.DyadicRank.TileController

/-! The previous bid survives a tie. Comparisons use a carry test
on the two variable charges, including the extra row allowance. -/
noncomputable section
namespace DyadicRank.MomentTrial
open Batch (bits)
open MomentWire (answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def compete (a b : Bid n) : Stage (Bid n) :=
  let z := TileController.below (width n) b.2 a.2
  send (if z.1 then b else a) z.2

theorem compete_spec (Y : ℕ) (a b : Bid n) (ha : a.2 < 2^width n) (hb : b.2 < 2^width n) :
    Runs Y (compete a b) (choose a b) (width n) := by
  simp only [compete,TileController.below_spec _ _ _ hb ha,decide_eq_true_eq,choose]
  exact sends _ _ _

def loop (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (f : ℕ → Colour n) : ℕ → Stage (Bid n)
  | 0 => bind (MomentScout.read o N M w) fun v => send ((fun _ => false),v) 0
  | k+1 =>
    bind (loop o N M w f k) fun a =>
    bind (checkBid o N M w (f k)) fun b => compete a b

def one (N : Input n) (M p : ℕ) := 6*n+(2*survey N M p+0)+width n

def bill (N : Input n) (M p k : ℕ) := survey N M p + k*one N M p

theorem loop_spec (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (f : ℕ → Colour n) (k : ℕ) :
    Runs (answerBits n M p) (loop o N M w f k) (best (charge o N M w) f k) (bill N M p k) := by
  induction k with
  | zero =>
    rw [loop,best,single,bill,Nat.zero_mul]
    apply Runs.next (read o N w hm hw hp)
    exact sends _ _ _
  | succ k ih =>
    have he : bill N M p (k+1) = bill N M p k + one N M p := by
      rw [bill,bill,Nat.succ_mul,Nat.add_assoc]
    rw [loop,best,he,one]
    apply Runs.next ih
    apply Runs.next (check_spec o N w hm hw hp (f k))
    apply compete_spec
    · rw [actual]
      exact charge_lt _ _ _ _ _
    · exact charge_lt o N M w (f k)

end DyadicRank.MomentTrial
