import MathProofs.DyadicRank.MomentTwinAuto

/-! Compare the two constant diagonals using only the label counts.
Keep the representations and start just one signed computation. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Batch (bits)
open Route (Input)
open Sieve.Pinned
variable {n p : ℕ}

def uniform (N : Input n) (b : Bool) := augment N (fun _ => b)

def candidate (N : Input n) (b : Bool) := discover (uniform N b)

def prefer (N : Input n) :=
  decide ((candidate N true).1.volume ≤ (candidate N false).1.volume)

def best (N : Input n) (M : ℕ) (w : Rows n p) :=
  min (units N (fun _ => true) M w) (units N (fun _ => false) M w)

theorem best_eq (N : Input n) (M : ℕ) (w : Rows n p) :
    units N (fun _ => prefer N) M w = best N M w := by
  let a := (canonical (uniform N true)).volume
  let b := (canonical (uniform N false)).volume
  let z := walks (MomentPrune.prune (MomentPrune.selected N M w) N)
  have he : prefer N = true ↔ a ≤ b := by
    change decide (a ≤ b) = true ↔ a ≤ b
    exact decide_eq_true_iff
  cases h : prefer N with
  | false =>
    have hb : b ≤ a := le_of_not_ge (fun hu => Bool.false_ne_true (h.symm.trans (he.mpr hu)))
    exact (min_eq_right (min_le_min hb (le_refl z))).symm
  | true => exact (min_eq_left (min_le_min (he.mp h) (le_refl z))).symm

def compareFee (n h : ℕ) :=
  4*n*(3*(h+1)+1) + 2*(3*h+3)^2 + 3*h+4

def pairPrice (n e h : ℕ) :=
  findPrice n (e+n) h + findPrice n (e+n) h + compareFee n h

def pairFee (N : Input n) :=
  (candidate N true).2 + (candidate N false).2 + compareFee n (bits n)

theorem pair_bound (N : Input n) : pairFee N ≤ pairPrice n (Arena.entries N) (bits n) :=
  Nat.add_le_add_right (Nat.add_le_add
    (discover_spec (uniform N true) (augmented_length N (fun _ => true))).2
    (discover_spec (uniform N false) (augmented_length N (fun _ => false))).2) _

def jointWrite (N : Input n) (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  let a := candidate N true
  let b := candidate N false
  let d := decide (a.1.volume ≤ b.1.volume)
  let t := if d then a.1 else b.1
  let y := t.writer N (fun _ => d) M w old
  (y.1,a.2+b.2+compareFee n (bits n)+y.2)

theorem jointWrite_eq (N : Input n) (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :
    let y := (canonical (uniform N (prefer N))).writer N (fun _ => prefer N) M w old
    jointWrite N M w old = (y.1,pairFee N+y.2) := by
  have he : (if prefer N then (candidate N true).1 else (candidate N false).1) =
      canonical (uniform N (prefer N)) := by
    cases prefer N <;> rfl
  dsimp only [jointWrite]
  unfold prefer at he
  rw [he] <;> rfl

end DyadicRank.MomentTwin
