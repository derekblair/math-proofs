import MathProofs.DyadicRank.MomentTrialRead
import MathProofs.DyadicRank.MomentLinkRun

/-! Count raw repetitions by a carry-in at each occurrence.
Use the last two adders for the order plus one and the survey score. -/
noncomputable section
namespace DyadicRank.MomentSep
open MomentTrial (Stage Runs base send sends)
open Route (Input)
variable {n B x y Y : ℕ}

def tally {α : Type} (B : ℕ) : List α → ℕ × ℕ
  | [] => (0,0)
  | _ :: xs =>
    let u := tally B xs
    let z := Bits.adc B u.1 0 1
    (z.1,u.2+z.2)

theorem tally_eq {α : Type} (xs : List α) (h : xs.length < 2^B) :
    tally B xs = (xs.length,xs.length*B) := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    rw [List.length_cons] at h
    have ht : xs.length < 2^B := by omega
    simp only [tally,ih ht,Bits.adc_spec B xs.length 0 1 ht (by omega) (by decide),
      Nat.add_zero,List.length_cons,Nat.succ_mul]

def quoteLeaf (B : ℕ) (G : Input n) (v : ℕ) : Stage ℕ :=
  let t := tally B (MomentLink.arcs G)
  let u := Bits.adc B n t.1 1
  let z := Bits.adc B u.1 v 0
  send z.1 (t.2+u.2+z.2)

theorem quote_leaf (G : Input n) (h : base G+x < 2^B) :
    Runs Y (quoteLeaf B G x) (base G+x) ((Arena.entries G+2)*B) := by
  have he : (MomentLink.arcs G).length < 2^B := by
    rw [MomentLink.arcs_length]
    unfold base at h
    omega
  have ht : n+Arena.entries G+1 = base G := by unfold base; omega
  have hu := Bits.adc_spec B n (Arena.entries G) 1 (by omega) (by omega) (by decide)
  have hz := Bits.adc_spec B (base G) x 0 (by omega) (by omega) (by decide)
  simp only [quoteLeaf,tally_eq _ he,MomentLink.arcs_length,hu,ht,hz,Nat.add_zero,
    show (Arena.entries G+2)*B = Arena.entries G*B+B+B by ring]
  exact sends _ _ _

def combine (B x y : ℕ) : Stage ℕ :=
  let z := Bits.adc B x y 0
  send z.1 z.2

theorem combine_eq (h : x+y < 2^B) : Runs Y (combine B x y) (x+y) B := by
  simp only [combine,Bits.adc_spec B x y 0 (by omega) (by omega) (by decide),Nat.add_zero]
  exact sends _ _ _

end DyadicRank.MomentSep
