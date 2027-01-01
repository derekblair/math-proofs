import MathProofs.DyadicRank.StoredWordAccess

/-! Separate openings from membership probes. A directory path
suffices for the former. One path in each of two tries pays for
every probe, even on a miss. -/
noncomputable section
namespace DyadicRank.StoredStream
open Route (Input)
variable {n q : ℕ} [Fact q.Prime]

def visits (q : ℕ) [Fact q.Prime] (N : Input n) (s t : Finset (Fin n)) :=
  let R := Sparse.support N s t
  let a := StoredPivot.plan (ZMod q) R
  let l := (a.batches.map Finset.card).sum + a.ids.card
  let b := probes q R a.ids + t.card*a.ids.card
  l*(width n+1)+b*readRate n

theorem visits_le (N : Input n) (s t : Finset (Fin n)) :
    visits q N s t ≤ StoredPivot.cutFee q N s t * readRate n := by
  refine le_trans ?_ (nodes_le (q := q) N s t)
  have h (l x y : ℕ) :
      l*(width n+1)+(x+y)*readRate n ≤ (l+x+y)*readRate n := by
    rw [add_assoc l x y,add_mul l (x+y)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) _
  let R := Sparse.support N s t
  let a := StoredPivot.plan (ZMod q) R
  exact h ((a.batches.map Finset.card).sum + a.ids.card) (probes q R a.ids) (t.card*a.ids.card)

def access (q : ℕ) [Fact q.Prime] (N : Input n) (s t : Finset (Fin n)) :=
  visits q N s t + cutColumns q N s t

theorem access_le (N : Input n) (s t : Finset (Fin n)) :
    access q N s t ≤ StoredPivot.cutFee q N s t * (readRate n+width n) := by
  rw [mul_add]
  exact Nat.add_le_add (visits_le N s t) (cut_le N s t)

end DyadicRank.StoredStream
