import MathProofs.DyadicRank.MomentJointSurvey

/-! At a chosen hub, remove its incident arcs only while computing
names and counters. Read back the resulting switches before
surveying the two restrictions of the original input. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Batch (bits)
open MomentPacked (room prepare addr)
open MomentTrial (Runs Stage Colour bind survey width)
open MomentWire (answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def send (N : Input n) (u : Fin n) (p : ℕ) : Stage (Colour n) := fun s =>
  let t := prepare (room n p) (puncture N u) s.toArray
  let f := MomentPacked.flags (room n p) n 1 t.1
  let z := MomentPeel.switches f t.1.toList
  (z.1,z.2.1,(t.2.1+n*(6*bits n+2))*(addr (bits n) p+2)+
    (t.2.2+n*MomentDensity.columns (bits n))+z.2.2)

theorem one_le (u : Fin n) : 1 ≤ bits n := by
  have he := Batch.lt_two_pow n
  have hu := u.isLt
  by_contra h
  rw [show bits n = 0 by omega,pow_zero] at he
  omega

set_option maxHeartbeats 1000000 in
theorem send_spec (N : Input n) (u : Fin n) (hm : 1 ≤ M) (hp : 3 ≤ p) :
    Runs (answerBits n M p) (send N u p) (colour N u 2)
      (MomentPacked.fee (puncture N u) p+6*n) := by
  intro s hs
  have ht := MomentPacked.fits n hm hp
  have ha : MomentPacked.limit (room n p) n ≤ s.toArray.size := by simpa using ht.trans hs
  obtain ⟨e,r,c⟩ := MomentPacked.prepare_spec (puncture N u) ha
  have he := MomentPacked.outside e
  have hf : MomentPacked.flags (room n p) n 1 (prepare (room n p) (puncture N u) s.toArray).1 =
      colour N u 2 := MomentPacked.flags_eq r (one_le u)
  have hn := (MomentPeel.flags_fit n).trans (MomentPeel.overlay n p hm)
  obtain ⟨hz,hk,hc⟩ := MomentTrial.switches (colour N u 2) hn _ (hs.trans_eq he.size.symm)
  simp only [send,hf,c]
  refine ⟨hz,⟨hk.size.trans he.size,fun j hj => (hk.tail j hj).trans (he.tail j (ht.trans hj))⟩,
    Nat.add_le_add ?_ hc⟩
  have h (v : ℕ) : n*v ≤ n*((bits n+1)*v) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  unfold MomentPacked.fee MomentPacked.probesAll MomentPacked.columnsAll
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_left (h _) _))
    (Nat.add_le_add_left (h _) _)

def select (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p) :=
  bind (send N u p) (measure o N u M w)

def traffic (N : Input n) (u : Fin n) (M p : ℕ) :=
  (MomentPacked.fee (puncture N u) p+6*n)+(3*survey N M p+width n)

theorem select_spec (o : Order (Fin n)) (N : Input n) (u : Fin n) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) :
    Runs (answerBits n M p) (select o N u M w) (choice o N u M w) (traffic N u M p) :=
  Runs.next (b := measure o N u M w) (send_spec N u hm hp) (measured o N u w hm hw (by omega))

end DyadicRank.MomentJoint
