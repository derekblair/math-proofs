import MathProofs.DyadicRank.MomentSepWidth

/-! One pass on the original input and seven on restrictions.
Only the winning writer runs. A tie keeps the original call. -/
noncomputable section
namespace DyadicRank.MomentSep
open Batch (bits)
open MomentTrial (Stage Runs bind send sends survey)
open MomentWire (answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ} {N : Input n} {w : Rows n p}

def pick (l r : Writer n M p) := if r.units < l.units then r else l

theorem pick_units (l r : Writer n M p) : (pick l r).units = min l.units r.units := by
  unfold pick
  split <;> omega

theorem pick_good {l r : Writer n M p} (hl : Good N w l) (hr : Good N w r) :
    Good N w (pick l r) := by
  unfold pick
  split <;> assumption

def priceTest (B : ℕ) (l r : Writer n M p) : Stage (Writer n M p) :=
  bind (l.poll B) fun x =>
  bind (r.poll B) fun y =>
    let t := TileController.below B y x
    send (if t.1 then r else l) t.2

theorem test_spec {l r : Writer n M p} {B : ℕ} (hl : Polled N l) (hr : Polled N r)
    (hx : l.units < 2^B) (hy : r.units < 2^B) :
    Runs (answerBits n M p) (priceTest B l r) (pick l r)
      (pollFee N M p B l.joins+(pollFee N M p B r.joins+B)) := by
  unfold priceTest
  apply Runs.next (hl B hx)
  apply Runs.next (hr B hy)
  simp only [TileController.below_spec _ _ _ hy hx,decide_eq_true_eq]
  exact sends _ _ _

def best (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (f : Flag n)
    (M : ℕ) (w : Rows n p) :=
  pick (call o N M w) (seven o N S f M w)

def measure (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n))
    (M : ℕ) (w : Rows n p) (f : Flag n) :=
  priceTest (width (bits n) (bits (Arena.entries N))) (call o N M w) (seven o N S f M w)

theorem measure_spec (o : Order (Fin n)) (N : Input n) (S : Finset (Fin n)) (f : Flag n)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Runs (answerBits n M p) (measure o N S M w f) (best o N S f M w)
      (8*survey N M p+(8*Arena.entries N+23)*width (bits n) (bits (Arena.entries N))) := by
  have hl := poll_call o (N := N) (G := N) le_rfl hm hw hp
  have hr := poll_seven o N S f hm hw hp
  have hx := (leaf_le o (N := N) (G := N) le_rfl M w).trans_lt
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans_lt (fits_width N))
  have hy := (seven_le o N S f M w).trans_lt (fits_width N)
  refine (test_spec hl hr hx hy).raise ?_
  let B := width (bits n) (bits (Arena.entries N))
  change pollFee N M p B 0+(pollFee N M p B 6+B) ≤ 8*survey N M p+(8*Arena.entries N+23)*B
  apply le_of_eq
  unfold pollFee
  ring

end DyadicRank.MomentSep
