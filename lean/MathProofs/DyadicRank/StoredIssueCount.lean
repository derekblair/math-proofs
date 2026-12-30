import MathProofs.DyadicRank.StoredHeadRectangle

/-! Count both input shores and the selected terms with the same
counter width. These counts feed the choice of a rectangle body and
the inherited index for the next level. -/
noncomputable section
namespace DyadicRank.StoredIssue
open Batch (bits lt_two_pow)
open StoredCut (span)
open StoredJet (Site)
open StoredBuild (Col bank direct)
open StoredNet (table scalar moments)
open StoredHead (decideBody decideBody_eq precision decisionFee)
variable {I : Type} {n p D k A c : ℕ}

def tally (A : ℕ) : List I → ℕ → ℕ × ℕ
  | [], c => (c,0)
  | _::xs, c =>
    let u := Bits.adc A c 0 1
    let z := tally A xs u.1
    (z.1,u.2+z.2)

theorem tally_spec (xs : List I) (h : c+xs.length < 2^A) :
    tally A xs c = (c+xs.length,xs.length*A) := by
  induction xs generalizing c with
  | nil => simp [tally]
  | cons x xs ih =>
    rw [List.length_cons] at h
    have ha := Bits.adc_spec A c 0 1 (by omega) (by positivity) (by decide)
    simp only [tally,ha,Nat.add_zero,ih (c := c+1) (by omega),List.length_cons,Nat.succ_mul]
    exact Prod.ext (by dsimp; omega) (Nat.add_comm _ _)

def byCount (D b q : ℕ) [Fact q.Prime] (s t : Finset (Fin n))
    (a : Fin p → Col n (Site n p)) (k : ℕ) (x y i : ℕ × ℕ) :=
  let R := span k i.1
  let z := decideBody (precision n p D) p x.1 y.1 k i.1
  let body := if z.2.1 then scalar (direct s t p p R) else moments q b s t p R (Nat.succ_pos _)
  ((table (bank s t R a)).bind body,z.1,z.2.2+(x.2+y.2+i.2))

def rectangle (D b q : ℕ) [Fact q.Prime] (xs ys : List (Fin n))
    (a : Fin p → Col n (Site n p)) (k : ℕ) (w : Col n (Site n p)) :=
  byCount D b q xs.toFinset ys.toFinset a k
    (tally (bits n) xs 0) (tally (bits n) ys 0) (tally (bits n) w 0)

theorem rectangle_eq (b q : ℕ) [Fact q.Prime] (xs ys : List (Fin n))
    (a : Fin p → Col n (Site n p)) (w : Col n (Site n p))
    (hx : xs.Nodup) (hy : ys.Nodup) (hw : w.length ≤ n) (hi : span k w.length ≤ D) :
    rectangle D b q xs ys a k w =
      (StoredNet.rectangle q b xs.toFinset ys.toFinset a (span k w.length) (Nat.succ_pos _),
        k+w.length,decisionFee (precision n p D) p+(xs.length+ys.length+w.length)*bits n) := by
  have hs : xs.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hx]
    exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le
  have ht : ys.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hy]
    exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le
  have h := lt_two_pow n
  unfold rectangle
  rw [tally_spec xs (A := bits n) (c := 0) (by omega),
    tally_spec ys (A := bits n) (c := 0) (by omega),
    tally_spec w (A := bits n) (c := 0) (by omega),Nat.zero_add,Nat.zero_add,Nat.zero_add]
  simp only [byCount,decideBody_eq p hs ht hi,decide_eq_true_eq,
    StoredNet.rectangle,StoredNet.body,
    List.toFinset_card_of_nodup hx,List.toFinset_card_of_nodup hy,Nat.add_mul]

end DyadicRank.StoredIssue
