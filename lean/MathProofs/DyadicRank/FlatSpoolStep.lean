import MathProofs.DyadicRank.FlatSpoolPut
import MathProofs.DyadicRank.FlatSpoolRelease
import MathProofs.DyadicRank.FlatInPlaceStep

/-! A tape state stores its layout and the written prefix.
The bound F and the array state occur only in the simulation proof. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Online (State)

structure Deck where
  slots : ℕ
  bits : ℕ
  tape : Strip

def view (v : State) : Deck := ⟨v.slots,v.bits,v.data.toList⟩

def action (v : Deck) : Op → (Option ℕ × Deck) × ℕ
  | .put w x =>
    let i := vacancy v.bits v.tape v.slots 0
    let z := total v.bits v.tape v.slots
    let j := max v.slots (i.1+1)
    let d := max v.bits (z.1+w)
    let t := commitWord v.slots v.bits j d z.1 v.tape x
    ((t.1.1,⟨j,d,t.1.2⟩),i.2+z.2+t.2)
  | .drop i =>
    let t := release v.slots v.bits v.tape i
    ((none,{v with tape := t.1}),t.2)

theorem action_spec {F : ℕ} (v : State) (op : Op) (hb : v.data.size ≤ F)
    (hz : span (edit v op).1.2 ≤ F) :
    let t := action (view v) op
    let r := edit v op
    t.1.1 = r.1.1 ∧ t.1.2 = view r.1.2 ∧
      t.2 ≤ price F*r.2.1 + (3*F+r.2.2) := by
  obtain ⟨m,c,b⟩ := v
  cases op with
  | drop i =>
    obtain ⟨he,_,hc⟩ := release_spec m c b i
    simp only [action,view,edit,he]
    exact ⟨trivial,trivial,(at_price hc hb).trans (Nat.le_add_right _ _)⟩
  | put w x =>
    obtain ⟨hi,ha⟩ := vacancy_spec c b m 0
    obtain ⟨hl,hp⟩ := total_spec c b m
    let j := max m ((findGap 0 c b m 0).1+1)
    let d := max c ((tally 0 c b m).1+w)
    obtain ⟨hu,he,hc⟩ := commitWord_spec m c j d (tally 0 c b m).1 b x hb hz
    have hv := at_price (add_cost ha hp) hb
    dsimp only [action,view,edit,issue,survey]
    rw [hi,hl,he,hu]
    refine ⟨rfl,rfl,?_⟩
    rw [Nat.mul_add,Nat.add_assoc (price F * _) (price F * _) _]
    exact Nat.add_le_add hv hc

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
