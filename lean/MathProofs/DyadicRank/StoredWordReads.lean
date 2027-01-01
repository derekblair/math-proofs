import MathProofs.DyadicRank.StoredWordPanelFeed

/-! Directory and membership probes count nodes visited by the
two tries. One request suffices to open a key list. Reading a bit
afresh, even from a previously opened row, pays both probes. -/
noncomputable section
namespace DyadicRank.StoredStream
open Route (Panel row fetch)
variable {n q : ℕ} [Fact q.Prime]

def readRate (n : ℕ) := 2*(width n+1)

def readBit (P : Panel n) (x y : Fin n) :=
  let a := fetch P x
  let b := fetch (a.1.getD (Route.empty n)).seen y
  (if b.1.isSome then 1 else 0,a.2+b.2)

theorem readBit_eq (P : Panel n) (x y : Fin n) :
    readBit P x y = (bit P x y,readRate n) := by
  dsimp only [readBit]
  rw [Route.fetch_cost,Route.fetch_cost,readRate,two_mul]
  rfl

theorem open_le (P : Panel n) (x : Fin n) : (fetch P x).2 ≤ readRate n := by
  rw [Route.fetch_cost,readRate,two_mul]
  exact Nat.le_add_right _ _

variable {I : Type} [LinearOrder I]

theorem opens_le (R : I → Finset (Fin n)) (u : Finset I) :
    u.card ≤ StoredPivot.batch (ZMod q) R u := by
  dsimp only [StoredPivot.batch,StoredPivot.scanFee]
  rw [Fintype.card_coe]
  have h : u.card ≤ u.card^2 := Nat.le_self_pow (by decide) _
  exact (h.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

def probes (q : ℕ) [Fact q.Prime] [Fintype I] (R : I → Finset (Fin n)) (u : Finset I) :=
  Fintype.card I * ((StoredPivot.run (ZMod q) (fun i : u => R i.val)).length * (u.card+1))

theorem probes_le [Fintype I] (R : I → Finset (Fin n)) (u : Finset I) :
    probes q R u ≤ StoredPivot.replayFee (ZMod q) R u := by
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.le_add_left _ u.card))
  exact Nat.mul_le_mul_left _ (by omega)

end DyadicRank.StoredStream
