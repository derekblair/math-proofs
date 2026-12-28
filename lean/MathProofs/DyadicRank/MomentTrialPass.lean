import MathProofs.DyadicRank.MomentScoutRead
import MathProofs.DyadicRank.MomentPeelBit
import MathProofs.DyadicRank.MomentTrialBest

/-! A successful outer probe can be shared by all surveys.
Only the tape returned by the preceding stage is available. -/
noncomputable section
namespace DyadicRank.MomentTrial
open MomentPeel (Pass)
open MomentReuse (Keeps)
open MomentWire (Cells answerBits)
open Route (Input)
open Sieve Sieve.Pinned

abbrev Stage (α : Type) := Cells → Pass α

def Runs {α : Type} (Y : ℕ) (a : Stage α) (x : α) (c : ℕ) : Prop :=
  ∀ s : Cells, Y ≤ s.length → (a s).1 = x ∧ Keeps Y s (a s).2.1 ∧ (a s).2.2 ≤ c

variable {α β : Type} {Y c d : ℕ} {a : Stage α} {b : α → Stage β} {x : α} {y : β}

def send (u : α) (r : ℕ) : Stage α := fun s => (u,s,r)

def bind (u : Stage α) (v : α → Stage β) : Stage β := fun s =>
  let z := u s
  let t := v z.1 z.2.1
  (t.1,t.2.1,z.2.2+t.2.2)

theorem sends (Y : ℕ) (x : α) (c : ℕ) : Runs Y (send x c) x c :=
  fun s _ => ⟨rfl,Keeps.refl _ s,le_rfl⟩

theorem Runs.next (ha : Runs Y a x c) (hb : Runs Y (b x) y d) :
    Runs Y (bind a b) y (c+d) := by
  intro s hs
  obtain ⟨he,hk,hc⟩ := ha s hs
  obtain ⟨hf,hl,hd⟩ := hb (a s).2.1 (hs.trans_eq hk.size.symm)
  simp only [bind,he]
  exact ⟨hf,hk.step hl,Nat.add_le_add hc hd⟩

theorem Runs.raise (ha : Runs Y a x c) (h : c ≤ d) : Runs Y a x d := by
  intro s hs
  obtain ⟨he,hk,hc⟩ := ha s hs
  exact ⟨he,hk,hc.trans h⟩

variable {n p M : ℕ}

theorem switches (f : Colour n) (h : n ≤ Y) :
    Runs Y (MomentPeel.switches f) f (6*n) := by
  intro s hs
  obtain ⟨he,hk,hc⟩ := MomentPeel.switches_spec f (h.trans hs)
  exact ⟨he,⟨hk.size,fun i hi => hk.tail i (h.trans hi)⟩,hc.le⟩

theorem read (o : Order (Fin n)) (N : Input n) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    Runs (answerBits n M p) (MomentScout.read o N M w) (MomentScout.score o N M w)
      (base N * MomentScout.rate (Batch.bits n) (Batch.bits M) p) :=
  fun _ hs => MomentScout.read_spec o N M w hm hw hp hs

end DyadicRank.MomentTrial
