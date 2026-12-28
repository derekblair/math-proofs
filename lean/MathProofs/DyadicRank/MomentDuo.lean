import MathProofs.DyadicRank.MomentSpliceStored
import MathProofs.DyadicRank.MomentFiveRun

/-! Compose two partial writers. The second gets the actual suffix
after the first answer. Neither capacity is an argument to the code. -/
noncomputable section
namespace DyadicRank.MomentDuo
open MomentWire (Cells answerBits)
open MomentReuse (Answer)
open MomentChoice (Reply)
open MomentSplice (merge)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M C F P : ℕ}

def Spec (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) (C F P : ℕ)
    (x : Reply n M p) : Prop :=
  (x.1 ≠ none ↔ C ≤ s.length) ∧ (C ≤ s.length → Answer N M w s F x.1) ∧ x.2+C ≤ P

theorem decline {N : Input n} {w : Rows n p} {s : Cells} {x : Reply n M p}
    (h : Spec N M w s C F P x) (hs : ¬ C ≤ s.length) : x.1 = none :=
  not_not.mp (mt h.1.mp hs)

theorem accept {N : Input n} {w : Rows n p} {s : Cells} {x : Reply n M p}
    (h : Spec N M w s C F P x) (hs : C ≤ s.length) :
    ∃ z, x.1 = some z ∧ Answer N M w s F (some z) ∧ z.tape.length = s.length := by
  obtain ⟨z,he,ha,hb,hc⟩ := h.2.1 hs
  exact ⟨z,he,⟨z,rfl,ha,hb,hc⟩,hc.2.size⟩

def price (n M p : ℕ) := 15*answerBits n M p+(2+p)*n

def capacity (C D Y : ℕ) := max C (Y+D)

def pair (f : Fin n → Bool) (x : Reply n M p) (next : Cells → Reply n M p) :
    Reply n M p :=
  match x.1 with
  | none => (none,x.2)
  | some l =>
    let y := next (l.tape.drop (answerBits n M p))
    let a := x.2+y.2+2*answerBits n M p
    match y.1 with
    | none => (none,a)
    | some r =>
      let z := merge M p f l.tape r.tape
      (some z,a+z.cost)

theorem five (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) :
    Spec N M w s (MomentFive.request o N M w) (MomentFive.boundary o N M w)
      (MomentFive.units o N M w * MomentFive.jointRate (Batch.bits n) (Batch.bits M) p)
      (MomentFive.run o N M w s) :=
  ⟨MomentFive.run_iff o N w hm hw hp s,(MomentFive.run_spec o N hn M w hm hw hp s).1,
    MomentFive.joint o N hn M w hm hw hp s⟩

end DyadicRank.MomentDuo
