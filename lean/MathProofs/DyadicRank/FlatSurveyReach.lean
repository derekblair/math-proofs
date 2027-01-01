import MathProofs.DyadicRank.FlatSurveyWalk

/-! At each call the original capacity is the frontier position
(count plus digit length) plus the length of the remaining suffix. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey

theorem walk_bounded (n : ℕ) : ∀ (s : List Unit), s.length ≤ n →
    ∀ (xs : List Bool), Short xs →
      Reached (s.length + amount xs + xs.length) xs (walk s xs) := by
  induction n with
  | zero =>
    intro s hs xs hx
    cases s with
    | nil => exact at_end xs hx
    | cons => simp at hs
  | succ n ih =>
    intro s hs xs hx
    cases s with
    | nil => exact at_end xs hx
    | cons u s =>
      rw [List.length_cons] at hs
      have ha := (ripple_eq xs).1
      have hy : Short (ripple xs).1 := (ripple_short hx).trans (Nat.le_succ _)
      rw [walk]
      rcases tick_eq xs with ⟨hl,ht⟩ | ⟨hl,hz,hf,ht⟩
      · have hr := ih s (by omega) _ hy
        have he : s.length + amount (ripple xs).1 + (ripple xs).1.length =
            s.length+1 + amount xs + xs.length := by omega
        rw [he] at hr
        simp only [ht s,List.length_cons]
        exact advance (xs := xs) (f := (ripple xs).2) (by omega) hr
      · cases s with
        | nil =>
          simp only [hf,List.length_cons,List.length_nil]
          refine ⟨hx,3*xs.length+5,Or.inr ⟨?_,hl,hz,rfl⟩,?_⟩
          · dsimp only
            omega
          · dsimp only
            omega
        | cons v s =>
          rw [List.length_cons] at hs
          have hr := ih s (by omega) _ hy
          have he : s.length + amount (ripple xs).1 + (ripple xs).1.length =
              s.length+1+1 + amount xs + xs.length := by omega
          rw [he] at hr
          simp only [ht v s,List.length_cons]
          exact advance (xs := xs) (f := 3+(ripple xs).2) (by omega) hr

theorem walk_eq (s : List Unit) : Reached s.length [] (walk s []) := by
  have h : Short [] := (by decide : 2^0 ≤ 2*0+1)
  have hr := walk_bounded s.length s le_rfl [] h
  exact hr

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey
