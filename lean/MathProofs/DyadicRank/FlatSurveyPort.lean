import MathProofs.DyadicRank.FlatSurveyCapacity

/-! After returning to the origin, move the frontier head to the
first blank or the marker. The crossed symbols supply the address
digits once. The editor starts at that new origin. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
open Cache.Slots.Deferred (cursorWidth)

def seek : List Bool → (ℕ × ℕ) × ℕ
  | [] => ((0,0),1)
  | b :: xs =>
    let t := seek xs
    ((t.1.1+1,if b then 2*t.1.2+1 else 2*t.1.2),t.2+2)

theorem seek_eq (xs : List Bool) :
    seek xs = ((xs.length,code xs),2*xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have he : 2*xs.length+1+2 = 2*(xs.length+1)+1 := by omega
    rw [seek,ih]
    cases b <;> exact Prod.ext rfl he

def port (s : List Unit) := (seek (walk s []).1).1

def setup (s : List Unit) := (walk s []).2 + (seek (walk s []).1).2

theorem port_eq (s : List Unit) :
    port s = (cursorWidth (capacity s),bias (cursorWidth (capacity s)) (capacity s)) := by
  have hw := (walk_eq s).1.width
  have he := complement (walk s []).1
  rw [hw] at he
  simp only [port,seek_eq,hw,capacity,bias]
  exact Prod.ext rfl (by dsimp only; omega)

theorem guard_eq (s : List Unit) (m c : ℕ) :
    let r := reserve (port s).1 (port s).2 m c
    (r.1 ≠ none ↔ stop 0 m c + cursorWidth (stop 0 m c) ≤ s.length) ∧
      r.2 = reserveFee (cursorWidth (capacity s)) 0 m c := by
  dsimp only
  rw [port_eq,← capacity_iff]
  obtain ⟨he,hf⟩ := biased_guard (bias_eq (Packed.vertex_fit (capacity s))) m c
  rw [reserve_eq _ 0 m c] at hf
  exact ⟨he,hf⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
