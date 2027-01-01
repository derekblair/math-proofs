import MathProofs.HasseJump.SignedRestriction

/-! # Returning to the original order using one witness per active interval -/

namespace HasseJump.Clique.Active
open HasseTreedepth

variable {V W : Type} {R : V → V → Prop} {T : W → W → Prop}
  {w : V × V → ℤ} {v : W × W → ℤ} {ι : W → V}

private theorem extend_values (inj : Function.Injective ι) (f : W → ℕ) :
    ∃ g : V → ℕ, ∀ i, g (ι i) = f i := by
  classical
  refine ⟨fun a => if h : ∃ i, ι i = a then f h.choose else 0,fun i => ?_⟩
  have e : ∃ j, ι j = ι i := ⟨i,rfl⟩
  dsimp only
  rw [dite_eq_left e,inj e.choose_spec]

variable [Fintype V] [Fintype W] [DecidableRel R] [DecidableRel T]
  [IsStrictOrder V R] [IsStrictOrder W T]

/-- Labels from the small instance put a strict gap between the two
active ends of every interval containing a deleted vertex. -/
theorem ascend (A : V → Prop) (inj : Function.Injective ι)
    (rel : ∀ i j, T i j ↔ R (ι i) (ι j))
    (kept : ∀ x, A x → ∃ i, ι i = x)
    (mid : ∀ x y z, A x → A y → ¬ A z → R x z → R z y →
      ∃ k, ¬ A (ι k) ∧ R x (ι k) ∧ R (ι k) y)
    {U : W → W → Bool} (h : Legal T v U)
    (eligible : ∀ i j, U i j = true →
      Covers R (ι i) (ι j) ∧ 0 ≤ w (ι i,ι j) ∧ A (ι i) ∧ A (ι j)) :
    ∃ S, Legal R w S ∧ readback ι S = U := by
  classical
  let S := fun x y => decide (∃ i j, ι i = x ∧ ι j = y ∧ U i j = true)
  have selected (x y) : S x y = true ↔ ∃ i j, ι i = x ∧ ι j = y ∧ U i j = true :=
    decide_eq_true_iff
  have back (i j) : S (ι i) (ι j) = U i j := by
    apply Bool.eq_iff_iff.mpr
    rw [selected]
    constructor
    · rintro ⟨a,b,l,r,e⟩
      rwa [inj l,inj r] at e
    · exact fun e => ⟨i,j,rfl,rfl,e⟩
  have hits (x y) (e : S x y = true) :
      Covers R x y ∧ 0 ≤ w (x,y) ∧ A x ∧ A y := by
    obtain ⟨i,j,rfl,rfl,b⟩ := (selected x y).mp e
    exact eligible i j b
  refine ⟨S,⟨⟨fun x y e => (coversB_eq_true R).mpr (hits x y e).1,?_,?_,?_⟩,
    fun x y e => (hits x y e).2.1⟩,funext fun i => funext (back i)⟩
  · intro x y z a b
    obtain ⟨i,j,rfl,rfl,e⟩ := (selected x y).mp a
    obtain ⟨l,k,u,rfl,s⟩ := (selected (ι i) z).mp b
    rw [inj u] at s
    exact congrArg ι (h.1.2.1 i j k e s)
  · intro x y z a b
    obtain ⟨j,i,rfl,rfl,e⟩ := (selected y x).mp a
    obtain ⟨k,l,rfl,u,s⟩ := (selected z (ι i)).mp b
    rw [inj u] at s
    exact congrArg ι (h.1.2.2.1 i j k e s)
  · obtain ⟨f,ok⟩ := h.1.2.2.2
    obtain ⟨g,eq⟩ := extend_values inj f
    refine spacing A g (fun x y e => (hits x y e).2.2) ?_ ?_
    · intro x y ax ay cov
      obtain ⟨i,rfl⟩ := kept x ax
      obtain ⟨j,rfl⟩ := kept y ay
      rw [back,eq,eq]
      exact ok _ _ ((coversB_eq_true T).mpr (keep_cover rel cov))
    · intro x y z ax ay idle xz zy
      obtain ⟨k,free,before,after⟩ := mid x y z ax ay idle xz zy
      obtain ⟨i,rfl⟩ := kept x ax
      obtain ⟨j,rfl⟩ := kept y ay
      rw [eq,eq]
      have a := along ok ((rel i k).mpr before)
      have b := along ok ((rel k j).mpr after)
      refine lt_of_le_of_ne (a.1.trans b.1) fun same => ?_
      obtain ⟨u,hit⟩ := (b.2 (le_antisymm b.1 (same.ge.trans a.1))).1
      exact free (eligible k u hit).2.2.1

end HasseJump.Clique.Active
