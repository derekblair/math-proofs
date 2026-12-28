import MathProofs.DyadicRank.MomentSepPair
import MathProofs.DyadicRank.MomentDuoPrefix
import MathProofs.DyadicRank.MomentTrialRead

/-! The price and space fields describe a writer. The action itself
does not take a size, a price or a proof of admission as input. -/
noncomputable section
namespace DyadicRank.MomentSep
open Batch (bits)
open MomentChoice (Reply)
open MomentDuo (Spec capacity)
open MomentWire (Cells answerBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n M p : ℕ} {N G : Input n} {w u v : Rows n p} {a c : Flag n}

structure Writer (n M p : ℕ) where
  run : Cells → Reply n M p
  need : ℕ
  reach : ℕ
  units : ℕ
  joins : ℕ
  poll : MomentTrial.Stage ℕ

def bill (z : Writer n M p) :=
  z.units*MomentFive.jointRate (bits n) (bits M) p + z.joins*(22*answerBits n M p)

def Good (N : Input n) (w : Rows n p) (z : Writer n M p) : Prop :=
  max z.reach (answerBits n M p) ≤ z.need ∧
    ∀ s, Spec N M w s z.need z.reach (bill z) (z.run s)

def call (o : Order (Fin n)) (G : Input n) (M : ℕ) (w : Rows n p) : Writer n M p :=
  ⟨MomentFive.run o G M w,MomentFive.request o G M w,MomentFive.boundary o G M w,
    MomentFive.units o G M w,0,
    MomentTrial.bind (MomentScout.read o G M w) fun x =>
      MomentTrial.send (MomentTrial.base G+x) 0⟩

theorem call_good (o : Order (Fin n)) (hn : ∀ x, x ∉ G x)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Good G w (call o G M w) := by
  constructor
  · simp only [call,MomentDuo.five_request,MomentWire.port]
    omega
  · intro s
    simp only [bill,call,Nat.zero_mul,Nat.add_zero]
    exact MomentDuo.five o G hn M w hm hw hp s

theorem restrict_good (o : Order (Fin n)) (hn : ∀ x, x ∉ G x)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (he : Paths N G a c) :
    Good N (box w a c) (call o G M (box w a c)) := by
  have ht := call_good o hn hm (small_box hw a c) hp
  unfold Good Spec MomentReuse.Answer at ht ⊢
  rw [entry_box he w] at ht
  exact ht

def join (l r : Writer n M p) : Writer n M p :=
  ⟨fun s => MomentJoint.pair (l.run s) r.run,capacity l.need r.need (answerBits n M p),
    MomentSplice.edge l.reach r.reach (answerBits n M p),l.units+r.units,l.joins+r.joins+1,
    MomentTrial.bind l.poll fun x => MomentTrial.bind r.poll fun y =>
      MomentTrial.send (x+y) 0⟩

theorem join_bill (l r : Writer n M p) :
    bill (join l r) = bill l + bill r + 22*answerBits n M p := by
  dsimp only [bill,join]
  ring

theorem join_good {l r : Writer n M p} (hw : ∀ j, small M (w j)) (he : Adds N u v w)
    (hl : Good N u l) (hr : Good N v r) : Good N w (join l r) := by
  constructor
  · have ha := hl.1
    have hb := hr.1
    dsimp only [join,capacity,MomentSplice.edge]
    omega
  · intro s
    rw [join_bill]
    exact pair_spec he hw ((le_max_right _ _).trans hl.1) (hl.2 s) hr.2

end DyadicRank.MomentSep
