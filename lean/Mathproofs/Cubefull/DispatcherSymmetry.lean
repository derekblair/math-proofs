import Mathproofs.Cubefull.Dispatcher

namespace CubefullSearch.IntBox.Dispatcher

/-- Exchange the two cubefull endpoints without changing the exponent
classes. This discharges the other three ordered largest-log pairs. -/
def swap (x : Vector) : Vector :=
  ![x 3,x 4,x 5,x 0,x 1,x 2]

@[simp] theorem sw_left (x : Vector) (i : Fin 3) : left (swap x) i = right x i := by
  fin_cases i <;> rfl

@[simp] theorem sw_right (x : Vector) (i : Fin 3) : right (swap x) i = left x i := by
  fin_cases i <;> rfl

@[simp] theorem sw_W₀ (x : Vector) : W₀ (swap x) = W₁ x := rfl
@[simp] theorem sw_W₁ (x : Vector) : W₁ (swap x) = W₀ x := rfl
@[simp] theorem sw_M₀ (x : Vector) : M₀ (swap x) = M₁ x := rfl
@[simp] theorem sw_M₁ (x : Vector) : M₁ (swap x) = M₀ x := rfl

@[simp] theorem sw_m (x : Vector) : m (swap x) = m x := by
  simp [m,add_comm]

@[simp] theorem sw_A (x : Vector) : A (swap x) = A x := by
  change x 3+x 0 = x 0+x 3
  ring

@[simp] theorem sw_B (x : Vector) : B (swap x) = B x := by
  change x 4+x 1 = x 1+x 4
  ring

@[simp] theorem sw_C (x : Vector) : C (swap x) = C x := by
  change x 5+x 2 = x 2+x 5
  ring

theorem Hard.swap {x : Vector} (h : Hard x) : Hard (swap x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact h.nonnegative 3
    · exact h.nonnegative 4
    · exact h.nonnegative 5
    · exact h.nonnegative 0
    · exact h.nonnegative 1
    · exact h.nonnegative 2
  · simpa only [sw_W₀] using h.budget₁
  · simpa only [sw_W₁] using h.budget₀
  · simpa only [sw_M₀] using h.fail₁
  · simpa only [sw_M₁] using h.fail₀
  · simpa only [sw_B,sw_C] using h.fail₂
  · simpa only [sw_m,sw_B] using h.rank₄
  · simpa only [sw_m,sw_C] using h.rank₅

theorem swap_modular (x : Vector) (i j : Fin 3)
    (f : R ≤ pureCost x i j ∨ (R ≤ progression₀ x i ∧ R ≤ progression₁ x j)) :
    R ≤ pureCost (swap x) j i ∨
      (R ≤ progression₀ (swap x) j ∧ R ≤ progression₁ (swap x) i) := by
  rcases f with hp | ⟨h₀,h₁⟩
  · apply Or.inl
    simp only [pureCost,sw_m,sw_left,sw_right] at hp ⊢
    linarith only [hp]
  · exact Or.inr ⟨by simpa only [progression₀,progression₁,sw_m,sw_W₀,sw_left] using h₁,
                    by simpa only [progression₀,progression₁,sw_m,sw_W₁,sw_right] using h₀⟩

private def legFlip (i : Fin 3) : Fin 3 :=
  if i=0 then 0 else if i=1 then 2 else 1

private def termFlip : Term → Term
  | .left i => .left (legFlip i)
  | .right j => .right (legFlip j)
  | .cross i j => .cross (legFlip i) (legFlip j)

private theorem leg_flip (A a b h : ℚ) (i : Fin 3) :
    leg A b a h (legFlip i) = leg A a b h i := by
  fin_cases i <;> norm_num [leg,legFlip]

private theorem term_flip (f A a b G c d α β h : ℚ) (i : Term) :
    term f A b a G d c α β h (termFlip i) = term f A a b G c d α β h i := by
  cases i <;> simp only [termFlip,term,leg_flip]

private theorem evalA (x : Vector) : RealFixture.a.eval x = A x := by
  rw [RealFixture.a,QRow.eval_add]
  simp [RealFixture.a1,RealFixture.a2,QRow.eval,A]

private theorem evalB (x : Vector) : RealFixture.b.eval x = B x := by
  rw [RealFixture.b,QRow.eval_add]
  simp [RealFixture.b1,RealFixture.b2,QRow.eval,B]

private theorem evalC (x : Vector) : RealFixture.c.eval x = C x := by
  simp [RealFixture.c,QRow.eval,C]

theorem bad4_shape (x : Vector) :
    cost4.failed x ↔ ∃ i, R ≤ term (C x) (A x) (x 0) (x 3) (B x) (x 1) (x 4)
      (3/14) (4/14) ((9/8)*(A x*B x)) i := by
  unfold cost4 SemanticRoot06.cost4 CostSpec.failed
  simp only [evalA,evalB,evalC]
  simp [R,RealFixture.a1,RealFixture.a2,RealFixture.b1,RealFixture.b2,QRow.eval]

theorem bad5_shape (x : Vector) :
    cost5.failed x ↔ ∃ i, R ≤ term (B x) (A x) (x 0) (x 3) (C x) (x 2) (x 5)
      (3/16) (5/16) ((9/8)*(A x*C x)) i := by
  unfold cost5 SemanticRoot06.cost5 CostSpec.failed
  simp only [evalA,evalB,evalC]
  simp [R,RealFixture.a1,RealFixture.a2,QRow.eval]

theorem bad4_swap {x : Vector} (bad : cost4.failed x) : cost4.failed (swap x) := by
  obtain ⟨i,hi⟩ := (bad4_shape x).mp bad
  apply (bad4_shape _).mpr
  refine ⟨termFlip i,?_⟩
  simp only [sw_A,sw_B,sw_C]
  change R ≤ term (C x) (A x) (x 3) (x 0) (B x) (x 4) (x 1)
      (3/14) (4/14) ((9/8)*(A x*B x)) (termFlip i)
  simpa only [term_flip] using hi

theorem bad5_swap {x : Vector} (bad : cost5.failed x) : cost5.failed (swap x) := by
  obtain ⟨i,hi⟩ := (bad5_shape x).mp bad
  apply (bad5_shape _).mpr
  refine ⟨termFlip i,?_⟩
  simp only [sw_A,sw_B,sw_C]
  change R ≤ term (B x) (A x) (x 3) (x 0) (C x) (x 5) (x 2)
      (3/16) (5/16) ((9/8)*(A x*C x)) (termFlip i)
  simpa only [term_flip] using hi

theorem cannot_all_fail (x : Vector) (h : Hard x) (i j : Fin 3)
    (hl : ∀ t, left x t ≤ left x i)
    (hr : ∀ t, right x t ≤ right x j)
    (modular : R ≤ pureCost x i j ∨
      (R ≤ progression₀ x i ∧ R ≤ progression₁ x j))
    (bad₄ : cost4.failed x) (bad₅ : cost5.failed x) : False := by
  rcases le_total i j with h₀ | h₁
  · exact cannot_all_fail_ordered x h i j h₀ hl hr modular bad₄ bad₅
  · apply cannot_all_fail_ordered (swap x) h.swap j i h₁
    · intro t
      simpa only [sw_left] using hr t
    · intro t
      simpa only [sw_right] using hl t
    · exact swap_modular x i j modular
    · exact bad4_swap bad₄
    · exact bad5_swap bad₅

end CubefullSearch.IntBox.Dispatcher

#print axioms CubefullSearch.IntBox.Dispatcher.cannot_all_fail
