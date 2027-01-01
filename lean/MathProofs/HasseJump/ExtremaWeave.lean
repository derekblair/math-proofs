import MathProofs.HasseJump.ExtremaGlue

/-! # Interleaving visible tokens without naming their witnesses in a row -/
namespace HasseJump.Extrema
open Finset Sheets SignedBags URMTreewidth
open scoped Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {A B : Finset V} {X Y : Finset I}

def weave (X Y : Finset I) (u v : I → ℕ) (G : (I → ℕ) → ℤ) : ℤ :=
  integral (X ∪ Y) fun z =>
    if Same X u z ∧ Same Y v z then
      polarity (X.image u).card * polarity (Y.image v).card * G z
    else 0

theorem weave_congr {u v s t : I → ℕ} (l : Same X u s) (r : Same Y v t)
    (G : (I → ℕ) → ℤ) : weave X Y u v G = weave X Y s t G := by
  have eq (z) : Same X u z ∧ Same Y v z ↔ Same X s z ∧ Same Y t z :=
    ⟨fun h => ⟨l.symm.trans h.1,r.symm.trans h.2⟩,fun h => ⟨l.trans h.1,r.trans h.2⟩⟩
  simp only [weave,eq,l.card,r.card]

theorem weave_pair (sep : Disjoint A B) (a : WeakOrder A) (b : WeakOrder B)
    (p : I → V) (sx : X.image p ⊆ A) (sy : Y.image p ⊆ B)
    (F : (V → ℕ) → ℤ) (G : (I → ℕ) → ℤ)
    (factor : ∀ f z, Same A f (rank a) → Same B f (rank b) →
      Same (X ∪ Y) (f ∘ p) z → F f = G z) :
    (∑ w : WeakOrder ↥(A ∪ B),
      if Same A (rank w) (rank a) ∧ Same B (rank w) (rank b)
      then charge w * F (rank w) else 0) =
    charge a * (charge b * weave X Y (rank a ∘ p) (rank b ∘ p) G) := by
  rw [splitSum (fun w : WeakOrder ↥(A ∪ B) => compress (X ∪ Y) (rank w ∘ p)),
    weave,integral,mul_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases ok : Same X (rank a ∘ p) (rank z) ∧ Same Y (rank b ∘ p) (rank z)
  · simp only [ite_eq_left ok]
    calc
      _ = (∑ w : WeakOrder ↥(A ∪ B),
          if (Same A (rank w) (rank a) ∧ Same B (rank w) (rank b)) ∧
            Same (X ∪ Y) (rank w ∘ p) (rank z) then charge w else 0) * G (rank z) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro w _
        by_cases h : Same (X ∪ Y) (rank w ∘ p) (rank z)
        · by_cases t : Same A (rank w) (rank a) ∧ Same B (rank w) (rank b)
          · simp [compress_eq,h,t.1,t.2,factor _ _ t.1 t.2 h]
          · simp only [compress_eq,h,ite_true,and_true,ite_eq_right t,zero_mul]
        · simp [compress_eq,h]
      _ = _ := by rw [named_bridge sep p sx sy a b z ok.1 ok.2]; ring
  · simp only [ite_eq_right ok,mul_zero]
    apply sum_eq_zero
    intro w _
    by_cases h : Same (X ∪ Y) (rank w ∘ p) (rank z)
    · have bad : ¬ (Same A (rank w) (rank a) ∧ Same B (rank w) (rank b)) := by
        intro t
        exact ok ⟨((same_image p X _ _).mp (t.1.symm.sub sx)).trans (h.sub subset_union_left),
          ((same_image p Y _ _).mp (t.2.symm.sub sy)).trans (h.sub subset_union_right)⟩
      simp only [ite_eq_right bad,ite_self]
    · simp [compress_eq,h]

/-- Pick representatives only in the proof, after fixing the restrictions
on the two children. The recurrence uses just the two visible orders. -/
theorem weave_integral (sep : Disjoint A B)
    (u v : (V → ℕ) → I → ℕ) (F : (V → ℕ) → ℤ)
    (G : (V → ℕ) → (V → ℕ) → (I → ℕ) → ℤ)
    (pick : ∀ g h, ∃ p : I → V, X.image p ⊆ A ∧ Y.image p ⊆ B ∧
      Same X (g ∘ p) (u g) ∧ Same Y (h ∘ p) (v h) ∧
      ∀ f z, Same A f g → Same B f h → Same (X ∪ Y) (f ∘ p) z → F f = G g h z) :
    integral (A ∪ B) F =
      integral A fun g => integral B fun h => weave X Y (u g) (v h) (G g h) := by
  rw [slice _ A]
  unfold integral
  apply sum_congr rfl
  intro a _
  rw [splitSum (fun w : WeakOrder ↥(A ∪ B) => compress B (rank w)),mul_sum]
  apply sum_congr rfl
  intro b _
  obtain ⟨p,sx,sy,l,r,t⟩ := pick (rank a) (rank b)
  dsimp only
  rw [← weave_congr l r,← weave_pair sep a b p sx sy F _ t]
  apply sum_congr rfl
  intro w _
  by_cases h : Same B (rank w) (rank b) <;> simp [compress_eq,h]

end
end HasseJump.Extrema
