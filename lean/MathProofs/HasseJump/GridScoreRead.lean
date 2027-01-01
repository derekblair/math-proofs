import MathProofs.HasseJump.GridScoreBound

/-! # Reading the values at a tight score

The positive arcs already fill all blocks. Two of their endpoint
values disagreeing across a constraint would complete a rectangle.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth Finset SignedDecisions

variable {V B X : Type} [Fintype V]

abbrev Records (b : V → B) (v : V → X) (w : V × V → ℤ)
    (S : Selection V) (l r : B → X) : Prop :=
  ∀ i, ∃ a c, (a,c) ∈ paid w S ∧ b a = i ∧ v a = l i ∧ v c = r i

variable [DecidableEq V] {b : V → B} {v : V → X} {up : V → Bool}
  {F : B → B → Prop} {R : V → V → Prop} [DecidableRel R] [IsStrictOrder V R]
  {w : V × V → ℤ} {good : B → X → X → Prop} {S : Selection V}

theorem recorded_values (h : Wiring b v up F R) (hw : Rewards b v up w good)
    (rank : ∃ f : B → ℕ, ∀ i j, F i j → f i < f j)
    (ok : Feasible (coversB R) S) {l r : B → X} (save : Records b v w S l r) :
    Compatible F good l r := by
  constructor
  · intro i
    obtain ⟨a,c,m,eq,left,right⟩ := save i
    rw [← eq] at left right ⊢
    rw [← left,← right]
    exact ((paid_iff hw).mp m).2.2.2.2
  · intro i j ij
    obtain ⟨a,c,m,eq,_,right⟩ := save i
    obtain ⟨d,e,n,eq',left',_⟩ := save j
    obtain ⟨s,lo,hi,bc,_⟩ := (paid_iff hw).mp m
    obtain ⟨t,ld,he,be,_⟩ := (paid_iff hw).mp n
    have forward : F (b a) (b e) := by rw [← be,eq,eq']; exact ij
    have reverse : F (b c) (b d) := by rw [← bc,eq,eq']; exact ij
    rw [← left',← right]
    by_contra ne
    have same := (rectangle ok s t ((h a e).mpr ⟨lo,he,Or.inr (Or.inl forward)⟩)
      ((h d c).mpr ⟨ld,hi,Or.inr (Or.inr ⟨reverse,ne⟩)⟩)).1
    obtain ⟨f,hf⟩ := rank
    exact (hf i j ij).ne (congrArg f (eq.symm.trans ((congrArg b same).trans eq')))

theorem decode_quota [Fintype B] [DecidableEq B]
    (h : Wiring b v up F R) (hw : Rewards b v up w good)
    (rank : ∃ f : B → ℕ, ∀ i j, F i j → f i < f j)
    (ok : Feasible (coversB R) S) (full : (Fintype.card B : ℤ) ≤ score w S) :
    ∃ l r, Compatible F good l r ∧ Records b v w S l r := by
  have le : Fintype.card B ≤ (paid w S).card :=
    Int.ofNat_le.mp (full.trans (score_le_paid hw S))
  have eq : (paid w S).image (fun e => b e.1) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,card_image_of_injOn (paid_inj h hw ok)]
      exact le)
  have all (i : B) : ∃ e ∈ paid w S, b e.1 = i := by
    have m : i ∈ (paid w S).image (fun e => b e.1) := by rw [eq]; exact mem_univ _
    exact mem_image.mp m
  choose p mp bp using all
  let l := fun i => v (p i).1
  let r := fun i => v (p i).2
  have saved : Records b v w S l r :=
    fun i => ⟨(p i).1,(p i).2,mp i,bp i,rfl,rfl⟩
  exact ⟨l,r,recorded_values h hw rank ok saved,saved⟩

end HasseJump.Clique.Grid
