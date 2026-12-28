import MathProofs.DyadicRank.FlatSurveyPort

/-! The only unassigned cell possible is a failed attempt to grow
the digit prefix. Its extra charge is covered by the same linear bound. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
open Cache.Slots.Deferred (cursorWidth)

theorem setup_exact (s : List Unit) :
    let u := capacity s
    let d := cursorWidth u
    (s.length = u+d ∧ setup s + 4*zeros (walk s []).1 = 9*u+5*d+2) ∨
    (s.length = u+d+1 ∧ zeros (walk s []).1 = d ∧ setup s = 9*u+4*d+6) := by
  obtain ⟨hs,c,hc,he⟩ := walk_eq s
  have hw := hs.width
  simp only [amount,zeros,List.length_nil] at he
  simp only [capacity,setup,seek_eq]
  rcases hc with ⟨hb,ht⟩ | ⟨hb,_,hz,ht⟩
  · left
    exact ⟨by omega,by omega⟩
  · right
    exact ⟨by omega,by omega,by omega⟩

theorem setup_bound (s : List Unit) : setup s ≤ 9*s.length+2 := by
  have he := setup_exact s
  dsimp only at he
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
