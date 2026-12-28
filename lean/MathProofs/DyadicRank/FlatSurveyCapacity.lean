import MathProofs.DyadicRank.FlatSurveyReach

/-! The payload and its own address digits must fit at the same
time. No candidate above the returned count has this property. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
open Cache.Slots.Deferred (cursorWidth)

/-- Logical size, used for specifications only. -/
def capacity (s : List Unit) := amount (walk s []).1

theorem bracket (s : List Unit) :
    capacity s + cursorWidth (capacity s) ≤ s.length ∧
    s.length < capacity s+1 + cursorWidth (capacity s+1) ∧
    s.length ≤ capacity s + cursorWidth (capacity s)+1 := by
  obtain ⟨hs,c,hc,_⟩ := walk_eq s
  have hw := hs.width
  have ht : Short (ripple (walk s []).1).1 := (ripple_short hs).trans (Nat.le_succ _)
  have hv := ht.width
  rw [(ripple_eq _).1] at hv
  unfold capacity
  rcases hc with ⟨hb,_⟩ | ⟨hb,hl,_,_⟩
  · have hm : cursorWidth (amount (walk s []).1) ≤ cursorWidth (amount (walk s []).1+1) :=
      Nat.clog_mono_right 2 (Nat.succ_le_succ (Nat.le_succ _))
    omega
  · omega

theorem capacity_iff (s : List Unit) (x : ℕ) :
    x ≤ capacity s ↔ x + cursorWidth x ≤ s.length := by
  obtain ⟨hlo,hhi,_⟩ := bracket s
  constructor
  · intro hx
    have hm : cursorWidth x ≤ cursorWidth (capacity s) :=
      Nat.clog_mono_right 2 (Nat.succ_le_succ hx)
    exact (Nat.add_le_add hx hm).trans hlo
  · intro h
    by_contra hn
    have hx : capacity s+1 ≤ x := Nat.lt_of_not_ge hn
    have hm : cursorWidth (capacity s+1) ≤ cursorWidth x :=
      Nat.clog_mono_right 2 (Nat.succ_le_succ hx)
    exact (Nat.not_le_of_lt hhi) ((Nat.add_le_add hx hm).trans h)

/-- Allowing an independent port width cannot enlarge the payload
when that port must also occupy cells of this tape. -/
theorem optimal_iff (s : List Unit) (x : ℕ) :
    x ≤ capacity s ↔ ∃ a : ℕ, x < 2^a ∧ x+a ≤ s.length := by
  rw [capacity_iff]
  constructor
  · exact fun h => ⟨_,Packed.vertex_fit x,h⟩
  · rintro ⟨a,ha,hb⟩
    have hw : cursorWidth x ≤ a := Nat.clog_le_of_le_pow ha
    exact (Nat.add_le_add_left hw x).trans hb

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
