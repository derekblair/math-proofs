import MathProofs.DyadicRank.PanelOrder
import MathProofs.DyadicRank.PanelSlots

/-! Equality by opposite carries and stable filtering by positional flags.
Charges add adder columns, Boolean gates and payload bit transfers.
Addresses, control and allocation are separate. -/
namespace DyadicRank.PanelDet
open Equiv PanelVote TileController
variable {n w : ℕ}

def same (w : ℕ) (x y : Fin n) : Bool × ℕ :=
  let a := below w x.val y.val
  let b := below w y.val x.val
  (!(a.1 || b.1), a.2+b.2+2)

theorem same_spec (hw : n ≤ 2^w) (x y : Fin n) :
    same w x y = (decide (x = y),2*w+2) := by
  have hx := x.isLt.trans_le hw
  have hy := y.isLt.trans_le hw
  rw [same,below_spec _ _ _ hx hy,below_spec _ _ _ hy hx]
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp [Fin.ext_iff]
    omega
  · simp [two_mul]

/-- Read x, i and j, select twice and write one image. -/
def exchange (w : ℕ) (i j x : Fin n) : Fin n × ℕ :=
  let a := same w x i
  let b := same w x j
  (if a.1 then j else if b.1 then i else x,a.2+b.2+6*w)

theorem exchange_spec (hw : n ≤ 2^w) (i j x : Fin n) :
    exchange w i j x = (swap i j x,10*w+4) := by
  simp only [exchange,same_spec hw,decide_eq_true_eq,swap_apply_def]
  exact Prod.ext rfl (by dsimp; omega)

/-- Two scan passes and a complete parity sweep. Each pass reads a
flag and reserves an index write. Each position also reads i and f(i),
compares them, and reserves a parity update. -/
def sweep (w n : ℕ) :=
  2*n*(w+1)+n*(n*(10*w+4)+(2*w+2)+2*w+1)

theorem sweep_le (w n : ℕ) :
    sweep w n ≤ (5*w+2)*(2*n+n*(2*n+2)) := by
  unfold sweep
  nlinarith [Nat.zero_le (w*n)]

def traffic (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 2*traffic w m + sweep w (2^(m+1))

theorem traffic_le (w m : ℕ) : traffic w m ≤ (5*w+2)*indexCost m := by
  induction m with
  | zero => simp [traffic,indexCost]
  | succ m ih =>
    rw [traffic,indexCost]
    nlinarith [sweep_le w (2^(m+1))]

theorem priced_le (b w m : ℕ) :
    allCost b m + 2*traffic w m ≤
      (76*b+1332000)*48^(m/2)*SevenWords.price b + 16*(5*w+2)*(2^m)^2 := by
  have h := (traffic_le w m).trans (Nat.mul_le_mul_left _ (indexCost_le m))
  nlinarith [allCost_le b m]

end DyadicRank.PanelDet
