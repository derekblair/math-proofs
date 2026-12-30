import MathProofs.HasseJump.SignedTransferLegal

/-! # Separating a signed instance along a monotone labelling

A cut can discard *comparisons* across its levels if all usable covers
stay inside a level. Merely discarding the negative covers would not
justify the same conclusion. Convexity prevents new covers, and spacing
the local labels restores all strict inequalities at once.
-/

namespace HasseJump.Clique.Active.Strata
open HasseTreedepth Finset SignedDecisions

variable {V : Type} [Fintype V] {R : V → V → Prop} [DecidableRel R]
  {T : V → V → Prop} [DecidableRel T] {w : V × V → ℤ} {c : V → ℕ}

omit [Fintype V] [DecidableRel R] [DecidableRel T] in
theorem internal (mono : ∀ a b, R a b → c a ≤ c b)
    (rel : ∀ a b, T a b ↔ R a b ∧ c a = c b) (a b : V) :
    Covers T a b ↔ Covers R a b ∧ c a = c b := by
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨ab,eq⟩ := (rel a b).mp e
    refine ⟨⟨ab,fun z az zb => ?_⟩,eq⟩
    have l := mono a z az
    have r := mono z b zb
    exact h z ((rel a z).mpr ⟨az,by omega⟩) ((rel z b).mpr ⟨zb,by omega⟩)
  · rintro ⟨⟨ab,h⟩,eq⟩
    exact ⟨(rel a b).mpr ⟨ab,eq⟩,fun z l r => h z ((rel a z).mp l).1 ((rel z b).mp r).1⟩

theorem legal (mono : ∀ a b, R a b → c a ≤ c b)
    (rel : ∀ a b, T a b ↔ R a b ∧ c a = c b)
    (tie : ∀ a b, Covers R a b → 0 ≤ w (a,b) → c a = c b) (S : Selection V) :
    Legal T w S ↔ Legal R w S := by
  have inside (a b) : coversB T a b = true ↔ coversB R a b = true ∧ c a = c b := by
    rw [coversB_eq_true,coversB_eq_true,internal mono rel]
  constructor
  · rintro ⟨⟨sub,out,inc,f,ok⟩,sign⟩
    let m := univ.sup f + 1
    refine ⟨⟨fun a b e => ((inside a b).mp (sub a b e)).1,out,inc,
      fun a => c a * m + f a,?_⟩,sign⟩
    intro a b e
    have le := mono a b ((coversB_eq_true _).mp e).1
    rcases le.eq_or_lt with eq | lt
    · have h := ok a b ((inside a b).mpr ⟨e,eq⟩)
      dsimp only
      rw [eq]
      exact ⟨fun s => congrArg (c b * m + ·) (h.1 s),fun s => Nat.add_lt_add_left (h.2 s) _⟩
    · have bound : f a < m := Nat.lt_succ_of_le (le_sup (f := f) (mem_univ a))
      have step : c a * m + m ≤ c b * m := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ lt
      exact ⟨fun s => (lt.ne (((inside a b).mp (sub a b s)).2)).elim,
        fun _ => (Nat.add_lt_add_left bound _).trans_le (step.trans (Nat.le_add_right _ _))⟩
  · rintro ⟨⟨sub,out,inc,f,ok⟩,sign⟩
    refine ⟨⟨?_,out,inc,f,fun a b e => ok a b ((inside a b).mp e).1⟩,sign⟩
    intro a b e
    have h := sub a b e
    exact (inside a b).mpr ⟨h,tie a b ((coversB_eq_true _).mp h) (sign a b e)⟩

theorem winners_eq [DecidableEq V] [IsStrictOrder V R] [IsStrictOrder V T]
    (mono : ∀ a b, R a b → c a ≤ c b)
    (rel : ∀ a b, T a b ↔ R a b ∧ c a = c b)
    (tie : ∀ a b, Covers R a b → 0 ≤ w (a,b) → c a = c b) :
    winners w T = winners w R := by
  ext S
  simp only [mem_winner,legal mono rel tie]

end HasseJump.Clique.Active.Strata
