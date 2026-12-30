import MathProofs.DyadicRank.MomentJointPair
import MathProofs.DyadicRank.MomentJointSelect

/-! Only the winning bid runs. A refusal in the second writer
can occur after the first writer has changed its prefix. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Batch (bits)
open MomentDuo (Spec capacity answer_le five)
open MomentTrial (Colour)
open MomentWire (Cells answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M : ℕ}

def request (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p) :=
  match choice o N u M w with
  | none => MomentFive.request o N M w
  | some f => capacity (MomentFive.request o (part N u f false) M w)
      (MomentFive.request o (part N u f true) M w) (answerBits n M p)

def boundary (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p) :=
  match choice o N u M w with
  | none => MomentFive.boundary o N M w
  | some f => MomentSplice.edge (MomentFive.boundary o (part N u f false) M w)
      (MomentFive.boundary o (part N u f true) M w) (answerBits n M p)

theorem span_le (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p) :
    max (boundary o N u M w) (answerBits n M p) ≤ request o N u M w := by
  unfold request boundary
  cases choice o N u M w with
  | none =>
    simp only [MomentDuo.five_request,MomentWire.port]
    omega
  | some f =>
    simp only [MomentDuo.five_request,capacity,MomentSplice.edge,MomentWire.port]
    omega

def route (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p)
    (b : Option (Colour n)) (s : Cells) : MomentChoice.Reply n M p :=
  match b with
  | none => MomentFive.run o N M w s
  | some f => pair (MomentFive.run o (part N u f false) M w s) (MomentFive.run o (part N u f true) M w)

def budget (o : Order (Fin n)) (N : Input n) (u : Fin n) (M : ℕ) (w : Rows n p) :=
  coefficient o N u M w * MomentFive.jointRate (bits n) (bits M) p + 22*answerBits n M p

set_option maxHeartbeats 1200000 in
theorem route_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (u : Fin n) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 2 ≤ p)
    (s : Cells) : Spec N M w s (request o N u M w) (boundary o N u M w) (budget o N u M w)
      (route o N u M w (choice o N u M w) s) := by
  have hpos : 0 < p := by omega
  rw [request,boundary,budget,coefficient_eq,route.eq_def]
  cases he : choice o N u M w with
  | none =>
    obtain ⟨ha,hb,hc⟩ := five o N hn M w hm hw hpos s
    exact ⟨ha,hb,hc.trans (Nat.le_add_right _ _)⟩
  | some f =>
    have hc : Closed N u f := by
      dsimp only [choice] at he
      split at he
      · rw [← Option.some.inj he]
        exact colour_closed _ _ _
      · contradiction
    dsimp only [units]
    rw [Nat.add_mul]
    exact pair_spec hc hp hw (answer_le o (part N u f false) M w)
      (five o _ (loopless hn u f false) M w hm hw hpos s)
      (five o _ (loopless hn u f true) M w hm hw hpos)

end DyadicRank.MomentJoint
