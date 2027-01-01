import MathProofs.HasseJump.BagLeafArrowFlow

/-! # Joining two tree metrics by a single edge -/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Profile.Arrow Sum

variable {I J : Type} {d : I → I → ℕ} {e : J → J → ℕ} {a : I} {b : J}

def weld (d : I → I → ℕ) (e : J → J → ℕ) (a : I) (b : J) : I ⊕ J → I ⊕ J → ℕ
  | .inl x, .inl y => d x y
  | .inr x, .inr y => e x y
  | .inl x, .inr y => d x a + 1 + e b y
  | .inr x, .inl y => e x b + 1 + d a y

theorem eq_zero (p : Metric d) {x y : I} (h : d x y = 0) : x = y := by
  by_contra n
  obtain ⟨_,_,lt⟩ := p.step x y n
  rw [p.sym y x,h] at lt
  omega

theorem across_step (p : Metric d) (q : Metric e) (a : I) (b : J) (x : I) (y : J) :
    ∃ z, weld d e a b (.inl x) z = 1 ∧
      weld d e a b (.inr y) z < weld d e a b (.inr y) (.inl x) := by
  by_cases h : x = a
  · exact ⟨.inr b,by simp [weld,h,p.self,q.self],by simp [weld,h,p.self]⟩
  obtain ⟨u,m,v⟩ := p.step x a h
  exact ⟨.inl u,m,by simp only [weld]; omega⟩

theorem weld_unique (p : Metric d) (q : Metric e) (a : I) (b : J) (r : I ⊕ J) (x : I)
    (y z : I ⊕ J) (l : weld d e a b (.inl x) y = 1) (h : weld d e a b (.inl x) z = 1)
    (u : weld d e a b r y < weld d e a b r (.inl x))
    (v : weld d e a b r z < weld d e a b r (.inl x)) : y = z := by
  cases y with
  | inl y =>
    cases z with
    | inl z =>
      cases r with
      | inl r => exact congrArg inl (p.unique r x y z l h u v)
      | inr r =>
        simp only [weld] at u v
        exact congrArg inl (p.unique a x y z l h (by omega) (by omega))
    | inr z =>
      simp only [weld] at h
      obtain rfl := eq_zero p (show d x a = 0 by omega)
      cases r <;> simp only [weld,p.self] at u v <;> omega
  | inr y =>
    simp only [weld] at l
    obtain rfl := eq_zero p (show d x a = 0 by omega)
    cases z with
    | inl z => cases r <;> simp only [weld,p.self] at u v <;> omega
    | inr z =>
      simp only [weld] at h
      exact congrArg inr ((eq_zero q (show e b y = 0 by omega)).symm.trans
        (eq_zero q (show e b z = 0 by omega)))

theorem weld_metric (p : Metric d) (q : Metric e) (a : I) (b : J) : Metric (weld d e a b) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro (x|x)
    · exact p.self x
    exact q.self x
  · rintro (x|x) (y|y)
    · exact p.sym x y
    · simp only [weld,p.sym a x,q.sym y b]; omega
    · simp only [weld,p.sym y a,q.sym b x]; omega
    exact q.sym x y
  · rintro (x|x) (y|y) (z|z) <;> simp only [weld]
    · exact p.triangle x y z
    · have := p.triangle x y a; omega
    · have := p.triangle x a z; omega
    · have := q.triangle b y z; omega
    · have := p.triangle a y z; omega
    · have := q.triangle x b z; omega
    · have := q.triangle x y b; omega
    exact q.triangle x y z
  · rintro (x|x) (y|y) ne
    · obtain ⟨z,h,u⟩ := p.step x y (fun i => ne (congrArg inl i))
      exact ⟨.inl z,h,u⟩
    · exact across_step p q a b x y
    · by_cases h : x = b
      · exact ⟨.inl a,by simp [weld,h,p.self,q.self],by simp [weld,h,q.self]⟩
      obtain ⟨u,m,v⟩ := q.step x b h
      exact ⟨.inr u,m,by simp only [weld]; omega⟩
    obtain ⟨z,h,u⟩ := q.step x y (fun i => ne (congrArg inr i))
    exact ⟨.inr z,h,u⟩
  · rintro (r|r) (x|x) (y|y) edge le <;> simp only [weld] at edge le ⊢
    · exact p.toward r x y edge le
    · have := p.triangle r a x; rw [p.sym a x] at this; omega
    · have := p.triangle r a y; omega
    · have := q.toward b x y edge (by omega); omega
    · have := p.toward a x y edge (by omega); omega
    · have := q.triangle r b y; omega
    · have := q.triangle r b x; rw [q.sym b x] at this; omega
    exact q.toward r x y edge le
  intro r x y z l h u v
  cases x with
  | inl x => exact weld_unique p q a b r x y z l h u v
  | inr x =>
    have inj : Function.Injective (Sum.swap : I ⊕ J → J ⊕ I) := by
      intro c w eq
      cases c <;> cases w <;> cases eq <;> rfl
    apply inj
    apply weld_unique q p b a r.swap x y.swap z.swap
    · cases y <;> exact l
    · cases z <;> exact h
    · cases r <;> cases y <;> exact u
    cases r <;> cases z <;> exact v

end HasseJump.Frontier.Detour.Leaf.Mark
