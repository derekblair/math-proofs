import MathProofs.DyadicRank.FlatRelocateGate
import MathProofs.DyadicRank.FlatRelocate

/-! A rejected move skips both the cell writer and the bit stream.
The column count here is for the guard only. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank)
variable {A k m c l s d : ℕ} {a : Pool m c} {b u : Bank}

def checkedMove (A k m c l s d : ℕ) (b u : Bank) : (Bool × Bank) × ℕ × ℕ :=
  let g := moveGate A k m c s d b
  if g.1 then
    let t := relocate k m c l s d b u
    ((true,t.1),g.2.1+t.2,g.2.2)
  else ((false,u),g.2)

theorem Image.move_refused (h : Image k a b) (hs : stop k m c < 2^A) (l : ℕ) (u : Bank)
    (hr : ¬ (m ≤ s ∧ a.pos m ≤ d)) :
    checkedMove A k m c l s d b u = ((false,u),gateBill A m c s d) := by
  simp only [checkedMove,h.moveGate_eq hs,decide_eq_true_eq,ite_eq_right hr]

theorem Image.move_checked (h : Image k a b) (hs : stop k m c < 2^A)
    (g : Image l (boot s d).1 u) (hm : m ≤ s) (hd : a.pos m ≤ d) :
    let t := checkedMove A k m c l s d b u
    let z := gateBill A m c s d
    t.1.1 = true ∧ t.2 = (z.1+(m*(cursorWidth c+cursorWidth d)+2*a.pos m),z.2) ∧
      ∃ q : Pool s d, Changed l u t.1.2 q ∧ q.pos s = a.pos m ∧ q.gap = a.gap ∧
        ∀ i w, q.read i w = a.read i w := by
  have hv : m ≤ s ∧ a.pos m ≤ d := ⟨hm,hd⟩
  obtain ⟨q,v,e,hr,hp⟩ := h.relocated g hm hd
  simp only [checkedMove,h.moveGate_eq hs,decide_eq_true_eq,ite_eq_left hv,hp]
  exact ⟨trivial,trivial,q,v,e.total,e.gap_eq hm,hr⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
