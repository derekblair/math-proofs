import MathProofs.HasseJump.PairProjectionPath

/-! # Recovering consistently oriented star centres

A surviving tail with two neighbours is a centre. All other tails
point to their unique head. This breaks the tie on a single edge.
-/

namespace HasseJump.PairProjection
open HasseTreedepth Finset
open scoped Classical

variable {V : Type} {r : V → V → Prop} {A : Finset V}

def Fan (R : V → V → Prop) (x : V) := ∃ y z, R x y ∧ R x z ∧ y ≠ z

def Move (R : V → V → Prop) (x y : V) :=
  (R x y ∧ ¬ Fan R x) ∨ (R y x ∧ Fan R y)

theorem destination {R : V → V → Prop}
    (flat : ∀ x y z, R x y → R y z → False)
    (fork : ∀ x y z w, R x y → R z y → R z w → x = z ∨ y = w)
    {x y} (step : Move R x y) :
    (∀ z, Move R x z → z = y) ∧ ¬ ∃ z, Move R y z := by
  have unique {a b c} (ab : R a b) (cb : R c b) (many : Fan R c) : a = c := by
    obtain ⟨u,v,cu,cv,ne⟩ := many
    by_contra diff
    exact ne (((fork a b c u ab cb cu).resolve_left diff).symm.trans
      ((fork a b c v ab cb cv).resolve_left diff))
  rcases step with ⟨xy,few⟩ | ⟨yx,many⟩
  · constructor
    · rintro z (⟨xz,_⟩ | ⟨zx,_⟩)
      · exact Classical.byContradiction fun ne => few ⟨z,y,xz,xy,ne⟩
      · exact (flat z x y zx xy).elim
    · rintro ⟨z,⟨yz,_⟩ | ⟨zy,big⟩⟩
      · exact flat x y z xy yz
      · exact few ((unique xy zy big).symm ▸ big)
  · constructor
    · rintro z (⟨xz,_⟩ | ⟨zx,_⟩)
      · exact (flat y x z yx xz).elim
      · exact unique zx yx many
    · rintro ⟨z,⟨_,few⟩ | ⟨zy,_⟩⟩
      · exact few many
      · exact flat z y x zy yx

theorem uniform_stars
    (flat : ∀ x y z, surviving (Covers r) A x y → surviving (Covers r) A y z → False)
    (fork : ∀ x y z w, surviving (Covers r) A x y → surviving (Covers r) A z y →
      surviving (Covers r) A z w → x = z ∨ y = w) :
    ∃ D : StarDeletion (HasseAdj r) A, ∃ side, D.Uniform side := by
  let R := surviving (Covers r) A
  let c (x) := if h : ∃ y, Move R x y then h.choose else x
  have move {x y} (a : Move R x y) : c x = y ∧ c y = y := by
    obtain ⟨unique,stop⟩ := destination flat fork a
    have has : ∃ z, Move R x z := ⟨y,a⟩
    unfold c
    rw [dif_pos has,dif_neg stop]
    exact ⟨unique _ has.choose_spec,rfl⟩
  have goes {x} (ne : x ≠ c x) : Move R x (c x) := by
    unfold c at ne ⊢
    split
    · rename_i h
      exact h.choose_spec
    · rename_i h
      rw [dif_neg h] at ne
      exact (ne rfl).elim
  have ends {x y} (xy : R x y) : c x = c y ∧ (x = c x ∨ y = c y) := by
    by_cases fan : Fan R x
    · obtain ⟨a,b⟩ := move (x := y) (y := x) (.inr ⟨xy,fan⟩)
      exact ⟨b.trans a.symm,.inl b.symm⟩
    obtain ⟨a,b⟩ := move (x := x) (y := y) (.inl ⟨xy,fan⟩)
    exact ⟨a.trans b.symm,.inr b.symm⟩
  let D : StarDeletion (HasseAdj r) A :=
    { center := c
      survives := by
        intro x hx
        by_cases e : x = c x
        · exact e ▸ hx
        rcases goes e with ⟨a,_⟩ | ⟨a,_⟩
        · exact a.2.1
        · exact a.1
      fixed := by
        intro x _
        by_cases e : x = c x
        · exact congrArg c e.symm
        exact (move (goes e)).2
      spoke := by
        intro x _ e
        rcases goes e with ⟨a,_⟩ | ⟨a,_⟩
        · exact .inl a.2.2
        · exact .inr a.2.2
      edge := by
        intro x y hx hy a
        rcases a with a | a
        · exact ends (x := x) (y := y) ⟨hx,hy,a⟩
        obtain ⟨eq,b⟩ := ends (x := y) (y := x) ⟨hy,hx,a⟩
        exact ⟨eq.symm,b.symm⟩ }
  refine ⟨D,fun y => decide (¬ Fan R y),?_⟩
  intro x _ ne
  change (if decide (¬ Fan R (c x)) then Covers r x (c x) else Covers r (c x) x)
  rcases goes (x := x) ne with ⟨a,_⟩ | ⟨a,b⟩
  · have few : ¬ Fan R (c x) := by
      rintro ⟨y,_,cy,_⟩
      exact flat x (c x) y a cy
    rw [if_pos (decide_eq_true few)]
    exact a.2.2
  have off : ¬ decide (¬ Fan R (c x)) = true := fun h => (of_decide_eq_true h) b
  rw [if_neg off]
  exact a.2.2

end HasseJump.PairProjection
