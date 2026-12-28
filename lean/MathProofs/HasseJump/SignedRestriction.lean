import MathProofs.HasseJump.SignedSpacing
import MathProofs.HasseJump.SignedTransfer

/-! # Restricting selections to retained names

Even if restriction turns a long comparison into a cover, it cannot
become an unselected tie. Every omitted intermediate is inactive.
-/

namespace HasseJump.Clique.Active
open HasseTreedepth

variable {V W : Type} {R : V → V → Prop} {T : W → W → Prop}
  {w : V × V → ℤ} {v : W × W → ℤ} {ι : W → V}

theorem keep_cover (rel : ∀ i j, T i j ↔ R (ι i) (ι j)) {i j : W}
    (h : Covers R (ι i) (ι j)) : Covers T i j :=
  ⟨(rel i j).mpr h.1,fun k a b => h.2 (ι k) ((rel i k).mp a) ((rel k j).mp b)⟩

variable [Fintype V] [Fintype W] [DecidableRel R] [DecidableRel T] [IsStrictOrder V R]

theorem descend (inj : Function.Injective ι)
    (rel : ∀ i j, T i j ↔ R (ι i) (ι j))
    (weight : ∀ i j, Covers R (ι i) (ι j) → v (i,j) = w (ι i,ι j))
    {S : V → V → Bool} (h : Legal R w S)
    (kept : ∀ x y, S x y = true → ∃ i, ι i = x) :
    Legal T v (readback ι S) := by
  have inside (i j) (hit : S (ι i) (ι j) = true) :=
    (coversB_eq_true R).mp (h.1.1 _ _ hit)
  obtain ⟨f,ok⟩ := h.1.2.2.2
  refine ⟨⟨fun i j hit => (coversB_eq_true T).mpr (keep_cover rel (inside i j hit)),
    fun i j k a b => inj (h.1.2.1 _ _ _ a b),
    fun i j k a b => inj (h.1.2.2.1 _ _ _ a b),fun i => f (ι i),?_⟩,?_⟩
  · intro i j e
    have edge := (coversB_eq_true T).mp e
    by_cases cov : Covers R (ι i) (ι j)
    · exact ok _ _ ((coversB_eq_true R).mpr cov)
    have lt := (rel i j).mp edge.1
    have strict : f (ι i) < f (ι j) := by
      refine lt_of_le_of_ne (along ok lt).1 fun eq => cov ⟨lt,?_⟩
      intro z iz zj
      have a := along ok iz
      have b := along ok zj
      obtain ⟨u,hit⟩ := (b.2 (le_antisymm b.1 (eq.ge.trans a.1))).1
      obtain ⟨k,rfl⟩ := kept _ _ hit
      exact edge.2 k ((rel i k).mpr iz) ((rel k j).mpr zj)
    exact ⟨fun hit => (cov (inside i j hit)).elim,fun _ => strict⟩
  · intro i j hit
    rw [weight i j (inside i j hit)]
    exact h.2 _ _ hit

end HasseJump.Clique.Active
