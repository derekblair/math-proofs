import MathProofs.DyadicRank.MomentPackedAddrFlags

/-! Run the addressed tests on the bank left by each preceding
comparison. Retain the original survey charge alongside the two
physical counts for the packed fields. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Batch (bits)
open MomentPeel (Pass)
open MomentTrial (Bid)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

def replay (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    ℕ → Meter (Pass (Bid n))
  | 0 => (loop o N M w 0 s,0,0)
  | j+1 =>
    bind (replay o N M w s j) fun z =>
    bind (panel (addr (bits n) p) (room n p) n j z.2.1.toArray) fun f =>
      let t := duel o N M w z.1 f z.2.1
      ((t.1,t.2.1,z.2.2+t.2.2),0,0)

theorem replay_bill (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (s : Cells) (j : ℕ) :
    Bill (addr (bits n) p) (replay o N M w s j) (loop o N M w j s)
      (n*(j*(6*bits n+2))) := by
  induction j with
  | zero => rw [Nat.zero_mul,Nat.mul_zero]; exact free _ _
  | succ j ih =>
    let u := n*(6*bits n+2)
    refine Bill.cost (c := n*(j*(6*bits n+2))+(u+0)) ?_ (by unfold u; ring)
    rw [replay]
    apply Bill.next ih
    apply Bill.next (panel_bill (address_lt n p _ le_rfl) j _)
    exact free _ (loop o N M w (j+1) s)

def trial (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :=
  bind (build (addr (bits n) p) (room n p) N s.toArray) fun b =>
    replay o N M w b.toList (bits n+1)

theorem trial_bill (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (s : Cells) (ha : limit (room n p) n ≤ s.toArray.size) :
    Bill (addr (bits n) p) (trial o N M w s)
      (loop o N M w (bits n+1) (prepare (room n p) N s.toArray).1.toList) (probesAll N) := by
  unfold trial probesAll
  apply Bill.next (build_bill (address_lt n p _ le_rfl) N s.toArray ha)
  exact replay_bill _ _ _ _ _ _

def surcharge (h p : ℕ) := probeRate h * (4*addr h p)

theorem trial_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p)
    (s : Cells) (ha : limit (room n p) n ≤ s.toArray.size) :
    (trial o N M w s).2.2 ≤ MomentTrial.base N*surcharge (bits n) p := by
  rw [surcharge,← Nat.mul_assoc]
  exact (trial_bill o N M w s ha).2.2.trans (Nat.mul_le_mul_right _ (probes_le N))

end DyadicRank.MomentPacked.Cursor
