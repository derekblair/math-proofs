import HasseStackReplay

/-! A terminating trace fixes the acceptance test for *all* candidate
words and fuel supplies. Compare two traces by replaying each with the
other one's length in reserve. No equality test on labels is needed. -/
namespace HasseCounting.Stack.Replay

variable {K L : Type} [DecidableEq K]

theorem halt_unique {p : Program (Port K) (Label L)} {input x y : List Bool} {a b : ℕ}
    (first : Trace p (some .header) (slots input [] [] []) none (slots [] [] [] x) a)
    (second : Trace p (some .header) (slots input [] [] []) none (slots [] [] [] y) b) :
    a = b ∧ x = y := by
  obtain ⟨s, hs, left⟩ := follow first (initial K input) (initial_eq input) b
  obtain ⟨t, ht, right⟩ := follow second (initial K input) (initial_eq input) a
  rw [Nat.add_comm b a, run_none] at left
  rw [run_none] at right
  have eq := left.symm.trans right
  have time : b = a := congrArg Prod.fst eq
  have same : s = t := congrArg (fun z => z.2.2) eq
  rw [same, ht] at hs
  exact ⟨time.symm, congrFun hs.symm .output⟩

variable [Fintype K]

theorem cutoff {p : Program (Port K) (Label L)} {input x : List Bool} {a : ℕ}
    (tr : Trace p (some .header) (slots input [] [] []) none (slots [] [] [] x) a)
    (fuel : ℕ) (y : List Bool) :
    accepts (run p fuel (some .header) (initial K input)) y = true ↔
      a ≤ fuel ∧ y = x := by
  rw [replay_iff]
  constructor
  · rintro ⟨b, hb, other⟩
    obtain ⟨rfl, rfl⟩ := halt_unique tr other
    exact ⟨hb, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨a, h, tr⟩

end HasseCounting.Stack.Replay
