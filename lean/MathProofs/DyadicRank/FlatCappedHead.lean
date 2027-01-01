import MathProofs.DyadicRank.FlatCappedPrefix
import MathProofs.DyadicRank.FlatSpoolClose

/-! At handle zero both prefix tallies are empty. Only the suffix
after the protected word has to move at checkout. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
variable {m c w : ℕ} {a : Pool m c} {x : Word w}

def headContacts (m c w : ℕ) := m*cursorWidth c + 3*cursorWidth c + 2*c - w

theorem first_contacts (h : a.Fits) (hx : a.read 0 w = some x) :
    readCost c 0 w + a.retireCost 0 + w = m*cursorWidth c + 3*cursorWidth c + 2*a.pos m ∧
      readCost c 0 w + a.retireCost 0 ≤ headContacts m c w ∧
      headContacts m c w ≤ 2*editLimit m c := by
  obtain ⟨hi,_,hl⟩ := hit hx
  have hp := pos_sep a hi
  have hu := h.bound
  have hd := cell_end (cursorWidth c) hi
  simp only [readCost,Pool.retireCost,Pool.tailSize,headContacts,editLimit,
    Pool.pos,Nat.zero_mul] at hp hd ⊢
  omega

def pullPrice (d : Deck) (w : ℕ) :=
  price d.tape.length * headContacts d.slots d.bits w

theorem checkout_head {d : Deck} {q : Pool d.slots d.bits}
    (h : Image 0 q d.tape.toArray) (hx : q.read 0 w = some x) :
    let u := checkout d.slots d.bits d.tape 0 w
    u.1.1 = some x ∧ Changed 0 d.tape.toArray u.1.2.toArray (q.close 0) ∧
      u.2 ≤ pullPrice d w ∧ (q.close 0).pos d.slots+w = q.pos d.slots ∧
      (∀ j, (q.close 0).read 0 j = none) ∧
      ∀ j, j ≠ 0 → ∀ v, (q.close 0).read j v = q.read j v := by
  obtain ⟨hv,g,hp,hz,ha⟩ := checkout_spec h hx
  have hl := (first_contacts h.fits hx).2.1
  exact ⟨hv,g,hp.trans (Nat.mul_le_mul_left _ hl),(session h.fits hx).2.2.2.1,hz,ha⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
