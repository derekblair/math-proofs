import MathProofs.DyadicRank.CompactClose
import MathProofs.DyadicRank.CompactScan

/-! Meter the length check, the prefix computation and all data
transfers. An invalid index makes no array access. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Slab (fetch put fetch_probes put_probes)
open Arena (Word narrow)
open Cache.Slots.Deferred (cursorWidth)
variable {m c i w : ℕ} {a : Pool m c}

def Pool.reader (a : Pool m c) (i w : ℕ) : Option (Word w) × ℕ :=
  let d := cursorWidth c
  if i < m then
    let t := fetch d (i*d) a.table
    if 0 < w ∧ t.1.val = w then
      let k := a.tally i
      let r := fetch w k.1 a.data
      (some r.1,t.2+k.2+r.2)
    else (none,t.2)
  else (none,0)

def readCost (c i w : ℕ) := cursorWidth c + i*cursorWidth c + w

theorem reader_eq (a : Pool m c) (i w : ℕ) :
    a.reader i w = (a.read i w,if i < m then
      (if 0 < w ∧ a.len i = w then readCost c i w else cursorWidth c) else 0) := by
  simp only [Pool.reader,Pool.read,readCost,Pool.len,Slab.load,tally_eq,fetch_probes]
  by_cases hi : i < m
  · simp only [hi, ↓reduceIte, true_and]
    split
    next hw => erw [ite_eq_left hw]
    next hw => erw [ite_eq_right hw]
  · simp [hi]

def Pool.retire (a : Pool m c) (i : ℕ) : (Bool × Pool m c) × ℕ :=
  let d := cursorWidth c
  if i < m then
    let t := fetch d (i*d) a.table
    if t.1.val = 0 then ((false,a),t.2) else
      let k := a.tally i
      let z := a.tally m
      let r := left (k.1+t.1.val) k.1 a.data (z.1-(k.1+t.1.val))
      let b := put d (i*d) (narrow d 0) a.table
      ((true,⟨b.1,r.1⟩),t.2+k.2+z.2+r.2+b.2)
  else ((false,a),0)

def Pool.retireCost (a : Pool m c) (i : ℕ) :=
  cursorWidth c + i*cursorWidth c + m*cursorWidth c + 2*a.tailSize i + cursorWidth c

theorem retire_eq (h : a.Fits) (i : ℕ) :
    a.retire i = if i < m then
      (if a.len i = 0 then ((false,a),cursorWidth c) else ((true,a.close i),a.retireCost i))
      else ((false,a),0) := by
  by_cases hi : i < m
  · have hm := (close_spec h hi).2.2
    have he : (fetch (cursorWidth c) (i*cursorWidth c) a.table).1.val = a.len i := rfl
    unfold Pool.tailSize at hm
    simp only [Pool.retire,ite_eq_left hi,he,tally_eq,fetch_probes,put_probes,hm,
      Pool.retireCost,Pool.tailSize,Pool.close,Pool.replace,Slab.store]
  · simp only [Pool.retire,ite_eq_right hi]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
