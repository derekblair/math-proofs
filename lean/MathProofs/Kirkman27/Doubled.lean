import MathProofs.Kirkman27.Change
import MathProofs.Kirkman27.Transversal

namespace Kirkman27.Rotational

/-- In the double construction one cyclic layer is closed. A block
meeting that layer twice cannot have its third point outside. -/
def cuts (layer : Bool) (t : Nat) :=
  let count (x : Nat) := if decide (x ≥ 13) == layer then 1 else 0
  xyz t (fun x y z => count x + count y + count z) == 2

def ClosedLayer (B : Nat → Prop) := ∃ l, ∀ t, B t → cuts l t = false

def closedIndex (s : Nat) := ∃ l, ∀ i, Hit s i → cuts l (triangle i) = false

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem cuts_move (d l : Bool) : allBelow (fun i =>
    cuts (l ^^ d) (triangle (change d i)) == cuts l (triangle i)) 1640 = true := by
  cases d <;> cases l <;> decide +kernel

theorem staysClosed {s t : Nat} (rel : Coordinates s t) (h : closedIndex s) : closedIndex t := by
  induction rel with
  | same => exact h
  | step d _ ih =>
    apply ih
    obtain ⟨l,hl⟩ := h
    refine ⟨l ^^ d,fun j hj => ?_⟩
    obtain ⟨i,hi,hs,rfl⟩ := hit_image.mp hj
    exact (beq_iff_eq.mp (allBelow_get (cuts_move d l) i hi)).trans (hl i hs)

theorem winner_open : ¬ closedIndex (selected (code winner)) := by
  rintro ⟨l,hl⟩
  cases l
  · have v := hl 581 (by decide +kernel)
    exact absurd v (by decide +kernel)
  · have v := hl 1237 (by decide +kernel)
    exact absurd v (by decide +kernel)

end Kirkman27.Rotational
