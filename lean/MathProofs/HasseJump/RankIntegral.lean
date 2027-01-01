import MathProofs.HasseJump.RankSheet

/-! # Signed integration on a union of two finite sheets

The unnormalised measure charges one minus sign per level. A join
therefore needs just one correction, for the common levels counted twice.
-/
namespace HasseJump.Sheets
open Finset URMTreewidth SignedBags
open scoped Classical

variable {V : Type} [DecidableEq V] {A B D : Finset V}

def polarity (n : ℕ) : ℤ := (-1)^n

theorem polarity_add (m n : ℕ) : polarity (m+n) = polarity m * polarity n :=
  pow_add _ _ _

theorem polarity_sq (n : ℕ) : polarity n * polarity n = 1 := by
  unfold polarity
  rw [← mul_pow]
  norm_num

def charge (a : WeakOrder A) := polarity a.numLevels.val

noncomputable def integral (D : Finset V) (F : (V → ℕ) → ℤ) :=
  ∑ w : WeakOrder D, charge w * F (rank w)

/-- Both sheets may be proper subsets of the ambient type. -/
theorem pair_charge (cover : A ∪ B = D) (a : WeakOrder A) (b : WeakOrder B)
    (u : Same (A ∩ B) (rank a) (rank b)) :
    (∑ w : WeakOrder D, if Same A (rank w) (rank a) ∧ Same B (rank w) (rank b)
      then charge w else 0) =
      charge a * charge b * polarity ((A ∩ B).image (rank a)).card := by
  subst D
  let l := (A ∩ B).toList
  have nd : l.Nodup := nodup_toList _
  have sep : l.toFinset = A ∩ B := by simp [l]
  have e := glue a b l nd sep (u.code (l := l) (fun _ hx => by simpa only [sep] using hx)) 0
  rw [classes _ _ nd,sep] at e
  have eq : (∑ w : WeakOrder ↥(A ∪ B),
      if Same A (rank w) (rank a) ∧ Same B (rank w) (rank b) then charge w else 0) =
      ∑ w : WeakOrder ↥(A ∪ B), if IsGluing a b w then sign w.numLevels.val 0 else 0 := by
    apply sum_congr rfl
    intro w _
    simp only [gluing,charge,polarity,sign,Nat.add_zero]
  rw [eq,e]
  simp only [charge,polarity,sign,Nat.add_zero,pow_add]
  ring

/-- Separate a fixed right-hand order. This also works when the
left sheet or its overlap is chosen as a function of that order. -/
theorem slice (D B : Finset V) (F : (V → ℕ) → ℤ) :
    integral D F =
      ∑ b : WeakOrder B, ∑ w : WeakOrder D,
        if Same B (rank w) (rank b) then charge w * F (rank w) else 0 := by
  unfold integral
  rw [splitSum (fun w : WeakOrder D => compress B (rank w))]
  simp only [compress_eq]

/-- Sum any observable that factors through the two restrictions. -/
theorem integrate_union (cover : A ∪ B = D)
    (F : (V → ℕ) → ℤ) (G : (V → ℕ) → (V → ℕ) → ℤ)
    (locality : ∀ f g h, Same A f g → Same B f h → F f = G g h) :
    integral D F =
      integral A fun g => integral B fun h =>
        if Same (A ∩ B) g h then polarity ((A ∩ B).image g).card * G g h else 0 := by
  rw [slice D A]
  unfold integral
  apply sum_congr rfl
  intro a _
  rw [splitSum (fun w : WeakOrder D => compress B (rank w)),mul_sum]
  apply sum_congr rfl
  intro b _
  dsimp only
  by_cases u : Same (A ∩ B) (rank a) (rank b)
  · rw [ite_eq_left u]
    calc
      _ = (∑ w : WeakOrder D,
            if Same A (rank w) (rank a) ∧ Same B (rank w) (rank b)
            then charge w else 0) * G (rank a) (rank b) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro w _
        by_cases l : Same A (rank w) (rank a)
        · by_cases r : Same B (rank w) (rank b)
          · simp only [compress_eq,l,r,ite_true,true_and,locality _ _ _ l r]
          · simp [compress_eq,r]
        · simp [l]
      _ = _ := by rw [pair_charge cover a b u]; ring
  · rw [ite_eq_right u,mul_zero,mul_zero]
    apply sum_eq_zero
    intro w _
    by_cases l : Same A (rank w) (rank a)
    · have r : ¬ Same B (rank w) (rank b) := fun t =>
        u ((l.symm.sub inter_subset_left).trans (t.sub inter_subset_right))
      simp [compress_eq,r]
    · simp [l]

end HasseJump.Sheets
