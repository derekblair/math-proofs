import MathProofs.DyadicRank.StoredRetainedSignal

/-! Each step changes exactly one name. The predecessor register
remains readable through its earlier address, including on self-use. -/
noncomputable section
namespace DyadicRank.StoredRetained.Lower
open StoredBit.Stream StoredLift
variable {I : Type} [DecidableEq I] {m q r : ℕ} {v d : ℕ → ZMod q}
  {e : I ≃ Fin m} {X : I → DualNumber (ZMod q)} {s : State q}

theorem Match.advance (h : Match e r v d X s) (hd : ∀ j, address r ≤ j → d j = 0)
    (j : I) (g : Tape.Gate I) :
    Match e r v d (Function.update X j (Tape.eval g X)) (step e s j g) := by
  let t := s.body ++ ports v r
  let u := command (q := q) (s.addr e) g
  have he : dst u (cursor t) = s.next+4 := by rw [dest,h.next]
  have hu : (step e s j g).body ++ ports v r = u :: t := rfl
  constructor
  · simp [step,h.size]
  · rw [hu,cursor,he]
    rfl
  · exact h.lower.trans (Nat.le_add_right ..)
  · exact h.legal_step g
  · exact ⟨h.spaced, (dest q (s.addr e) g _).symm.le⟩
  · intro i
    rw [hu,StoredBit.Stream.live,Finset.mem_insert,he]
    by_cases hi : i = j
    · subst i
      exact Or.inl (step_here e s j g h.size)
    · rw [step_other e s j g hi]
      exact Or.inr (h.live i)
  · intro i
    rw [hu]
    by_cases hi : i = j
    · subst i
      rw [Function.update_self,step_here e s j g h.size,← h.next,
        fresh hd (h.lower.trans_eq h.next.symm)]
      exact congrArg (Tape.eval g) (funext h.value)
    · rw [Function.update_of_ne hi,step_other e s j g hi,prior (h.live i)]
      exact h.value i

theorem Match.run (h : Match e r v d X s) (hd : ∀ j, address r ≤ j → d j = 0)
    (cs : Tape.Code I) : Match e r v d (Tape.run cs X) (translate e cs s) := by
  induction cs generalizing X s with
  | nil => exact h
  | cons a cs ih =>
    obtain ⟨j,g⟩ := a
    exact ih (h.advance hd j g)

end DyadicRank.StoredRetained.Lower
