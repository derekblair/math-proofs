import MathProofs.HasseJump.ExpressionCoreGridObstruction

/-! # When the complete list of low-rank sides fits

Above a proposed polynomial exponent, every fixed palette must bound
the input size. For connected inputs with degree bounded in terms of
the palette, this condition also suffices at the very same exponent.
Varying the grid size rules out every exponent, even after screening.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param
open Profiles (width target)
open Parts (ByPalette)
open Exterior (Tapes)

section
variable {d : Bool} {A : Poset → Prop} {D : ℕ → ℕ}

/-- The necessary bound uses no connectivity or degree assumption. -/
theorem size_necessary {g : ℕ → ℕ} {j : ℕ}
    (bound : ∀ p, A p → mass p (width d p) ≤ g (width d p) * (p.code.N+1)^j)
    (p : Poset) (hp : A p) (high : j < width d p) :
    p.code.N < cutoff (g (width d p)) j 0 := by
  by_contra! big
  have many := choose_large big
  rw [Nat.sub_zero] at many
  exact many.not_ge ((mass_large _ high).trans (bound p hp))

theorem exponent_iff (con : ∀ p, A p → Connected p)
    (deg : ∀ p, A p → Degree p (D (width d p))) (j : ℕ) :
    (∃ g : ℕ → ℕ, ∀ p, A p → mass p (width d p) ≤ g (width d p) * (p.code.N+1)^j) ↔
    ∃ f : ℕ → ℕ, ∀ p, A p → j < width d p → p.code.N ≤ f (width d p) := by
  constructor
  · rintro ⟨g,bound⟩
    exact ⟨fun k => cutoff (g k) j 0,fun p hp high => (size_necessary bound p hp high).le⟩
  rintro ⟨f,small⟩
  let c := fun k => 2^(k*(D k*(D k+1))+1)
  refine ⟨fun k => max (2^f k) (c k),fun p hp => ?_⟩
  by_cases high : j < width d p
  · have le := (mass_le p (width d p)).trans (Nat.pow_le_pow_right (by decide) (small p hp high))
    exact (le.trans (le_max_left _ _)).trans (Nat.le_mul_of_pos_right _
      (Nat.pow_pos (Nat.succ_pos _)))
  refine (degree_bound (con p hp) (deg p hp) _).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_of_not_gt high))

theorem few_iff (con : ∀ p, A p → Connected p)
    (deg : ∀ p, A p → Degree p (D (width d p))) :
    Few d A ↔ ∃ (j : ℕ) (f : ℕ → ℕ), ∀ p, A p → j < width d p → p.code.N ≤ f (width d p) := by
  constructor
  · rintro ⟨g,j,bound⟩
    exact ⟨j,(exponent_iff con deg j).mp ⟨g,bound⟩⟩
  rintro ⟨j,h⟩
  obtain ⟨g,bound⟩ := (exponent_iff con deg j).mpr h
  exact ⟨g,j,bound⟩

theorem writer_size_iff (con : ∀ p, A p → Connected p)
    (deg : ∀ p, A p → Degree p (D (width d p))) :
    (∃ t, treeModel.Runs (optimalList d) t ∧ ByPalette d A t) ↔
      ∃ (j : ℕ) (f : ℕ → ℕ), ∀ p, A p → j < width d p → p.code.N ≤ f (width d p) :=
  (writer_iff d A).trans (few_iff con deg)

theorem exact_of_size_bound (con : ∀ p, A p → Connected p)
    (deg : ∀ p, A p → Degree p (D (width d p))) {j : ℕ} {f : ℕ → ℕ}
    (small : ∀ p, A p → j < width d p → p.code.N ≤ f (width d p)) (M : CostModel) :
    Tapes M d A id :=
  exact_of_few d M ((few_iff con deg).mpr ⟨j,f,small⟩)

end

/-- Both readings survive all choices of reference and hints. In
particular, `remains` entails connectivity and distinct order profiles. -/
def Failures (e l r : ℕ) (p : Poset) :=
  p.code.height = 2 ∧ Degree p 4 ∧ (∃ x, (neighbors (target false p) x).card = 4) ∧
    (∃ m n : ℕ, ∃ f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin p.code.N,
      ∀ x y, target false p (f x) (f y) ↔ Tail x y) ∧
    ∀ d, Blocked d e l r p ∧ remains d e l p ∧ ∀ X H, Reduced (Traces.screen d e X H) p

/-- For any proposed coefficient and exponent one order defeats
the bound in both readings. The grid dimension depends on the
exponent, while the coefficient affects only the path length. -/
theorem exceeds (e l r : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    ∃ p, Failures e l r p ∧ ∀ d, g (width d p) * (p.code.N+1)^j < mass p (width d p) := by
  let h := max (scale e l) (max r (j+1))
  let m := 6*h
  let c := Param.sup g (m+2)
  let n := threshold (m+2) e l + cutoff c j 0
  have base : scale e l ≤ h := le_max_left _ _
  have rank : r ≤ h := (le_max_left _ _).trans (le_max_right _ _)
  have high : j+1 ≤ h := (le_max_right _ _).trans (le_max_right _ _)
  unfold scale at base
  obtain ⟨p,f,adj,eq,ht,deg,top,ok⟩ := obstruction (m := m) (h := h) (e := e) (l := l)
    rfl (by omega) (by omega) (by omega) n (by unfold n; omega)
  refine ⟨p,⟨ht,deg,top,⟨m,n,f,adj⟩,fun d => ?_⟩,fun d => ?_⟩
  · obtain ⟨_,_,block,keep,any,_⟩ := ok d
    refine ⟨fun k t pres => ?_,keep,any⟩
    obtain ⟨S,sub,le,hard⟩ := block k t pres
    exact ⟨S,sub,rank.trans le,hard⟩
  obtain ⟨lo,hi,_⟩ := ok d
  have big : cutoff c j 0 ≤ p.code.N := by rw [eq]; unfold n; omega
  have many := choose_large big
  rw [Nat.sub_zero] at many
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Param.le_sup g hi))
    (many.trans_le (mass_large _ (high.trans lo)))

theorem not_few (d : Bool) (e l r : ℕ) : ¬ Few d (Failures e l r) := by
  rintro ⟨g,j,bound⟩
  obtain ⟨p,hp,big⟩ := exceeds e l r g j
  exact (big d).not_ge (bound p hp)

theorem no_writer (d : Bool) (e l r : ℕ) :
    ¬ ∃ t, treeModel.Runs (optimalList d) t ∧ ByPalette d (Failures e l r) t :=
  mt (writer_iff d _).mp (not_few d e l r)

end HasseJump.Clique.Search.Cores.Traces.Grid
