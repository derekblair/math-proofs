import MathProofs.DyadicRank.MomentSepPair
import MathProofs.DyadicRank.MomentDuoPrefix
import MathProofs.DyadicRank.MomentSepCounter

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
  poll : ℕ → MomentTrial.Stage ℕ

def bill (z : Writer n M p) :=
  z.units*MomentFive.jointRate (bits n) (bits M) p + z.joins*(22*answerBits n M p)

def Good (N : Input n) (w : Rows n p) (z : Writer n M p) : Prop :=
  max z.reach (answerBits n M p) ≤ z.need ∧
    ∀ s, Spec N M w s z.need z.reach (bill z) (z.run s)

def call (o : Order (Fin n)) (G : Input n) (M : ℕ) (w : Rows n p) : Writer n M p :=
  ⟨MomentFive.run o G M w,MomentFive.request o G M w,MomentFive.boundary o G M w,
    MomentFive.units o G M w,0,
    fun B => MomentTrial.bind (MomentScout.read o G M w) (quoteLeaf B G)⟩

theorem call_good (o : Order (Fin n)) (hn : ∀ x, x ∉ G x)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Good G w (call o G M w) := by
  have bound (x y z t : ℕ) (e : z = max x (max t y)) : max x y ≤ z :=
    (max_le_max le_rfl (le_max_right t y)).trans_eq e.symm
  have free (a b : ℕ) : a + 0*b = a := by rw [Nat.zero_mul,Nat.add_zero]
  have cost : bill (call o G M w) =
      MomentFive.units o G M w * MomentFive.jointRate (bits n) (bits M) p :=
    free (MomentFive.units o G M w * MomentFive.jointRate (bits n) (bits M) p)
      (22*answerBits n M p)
  refine ⟨bound (MomentFive.boundary o G M w) (answerBits n M p)
    (MomentFive.request o G M w) (MomentWire.seedBits n M p)
    (MomentDuo.five_request o G M w),fun s => ?_⟩
  rw [cost]
  exact MomentDuo.five o G hn M w hm hw hp s

theorem restrict_good (o : Order (Fin n)) (hn : ∀ x, x ∉ G x)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) (he : Paths N G a c) :
    Good N (box w a c) (call o G M (box w a c)) := by
  have ht := call_good (w := box w a c) o hn hm (small_box hw a c) hp
  refine ⟨ht.1,fun s => ?_⟩
  obtain ⟨hfit,hans,hbill⟩ := ht.2 s
  refine ⟨hfit,fun hc => ?_,hbill⟩
  obtain ⟨z,hz,heq,hsize,hkeep⟩ := hans hc
  rw [entry_box he w] at heq
  exact ⟨z,hz,heq,hsize,hkeep⟩

def join (l r : Writer n M p) : Writer n M p :=
  ⟨fun s => MomentJoint.pair (l.run s) r.run,capacity l.need r.need (answerBits n M p),
    MomentSplice.edge l.reach r.reach (answerBits n M p),l.units+r.units,l.joins+r.joins+1,
    fun B => MomentTrial.bind (l.poll B) fun x => MomentTrial.bind (r.poll B) (combine B x)⟩

theorem join_bill (l r : Writer n M p) :
    bill (join l r) = bill l + bill r + 22*answerBits n M p := by
  dsimp only [bill,join]
  ring

theorem join_good {l r : Writer n M p} (hw : ∀ j, small M (w j)) (he : Adds N u v w)
    (hl : Good N u l) (hr : Good N v r) : Good N w (join l r) := by
  constructor
  · dsimp only [join,capacity,MomentSplice.edge]
    exact max_le (max_le_max hl.1 (Nat.add_le_add_left hr.1 _))
      (((le_max_right _ _).trans hl.1).trans (le_max_left _ _))
  · intro s
    rw [join_bill]
    exact pair_spec he hw ((le_max_right _ _).trans hl.1) (hl.2 s) hr.2

end DyadicRank.MomentSep
