import MathProofs.DyadicRank.PinnedRoles

/-! Middle roles use the same edge predicate. Swapping their images
preserves each product when the two rows have zero two-by-two minors.
The argument works over the integers even for vanishing weights. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Finset
open scoped Classical
variable {n p : ℕ}

private def permuteMiddle (e : Equiv.Perm (Fin p)) :
    (Fin p → Fin n) ≃ (Fin p → Fin n) where
  toFun f := f ∘ e
  invFun f := f ∘ e.symm
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

private theorem summand_permute (N : Fin n → List (Fin n)) (w : Rows n p)
    (x y : Fin n) (f : Fin p → Fin n) (e : Equiv.Perm (Fin p))
    (hm : monomial w x y f = monomial w x y (f ∘ e)) :
    summand N w x y f = summand N w x y (permuteMiddle e f) := by
  let valid := fun a : Fin n => a ≠ x ∧ a ≠ y ∧ a ∈ N x ∧ y ∈ N a
  have hi : Function.Injective f ↔ Function.Injective (f ∘ e) := by
    refine ⟨fun h => h.comp e.injective,?_⟩
    intro h i j hij
    obtain ⟨u,rfl⟩ := e.surjective i
    obtain ⟨v,rfl⟩ := e.surjective j
    exact congrArg e (h (show (f ∘ e) u = (f ∘ e) v from hij))
  have hv : (∀ i, valid (f i)) ↔ ∀ i, valid ((f ∘ e) i) := by
    refine ⟨fun h i => h (e i),?_⟩
    intro h i
    obtain ⟨u,rfl⟩ := e.surjective i
    exact h u
  unfold summand
  exact if_congr Iff.rfl (if_congr (and_congr hi hv) hm rfl) rfl

private theorem monomial_swap (w : Rows n p) (i j : Fin p) (hne : i ≠ j)
    (h : ∀ u v, w (.inr i) u * w (.inr j) v = w (.inr i) v * w (.inr j) u)
    (x y : Fin n) (f : Fin p → Fin n) :
    monomial w x y f = monomial w x y (f ∘ Equiv.swap i j) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne.symm,mem_univ j⟩
  have peel (g : Fin p → ℤ) :
      (∏ k, g k) = g i * g j * ∏ k ∈ (univ.erase i).erase j, g k := by
    rw [← mul_prod_erase _ g (mem_univ i),← mul_prod_erase _ g hj,mul_assoc]
  unfold monomial
  refine congrArg (fun z : ℤ => w (.inl false) x * w (.inl true) y * z) ?_
  rw [peel (fun k => w (.inr k) (f k)),peel (fun k => w (.inr k) ((f ∘ Equiv.swap i j) k))]
  apply congrArg₂ (· * ·)
  · simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact h _ _
  · refine prod_congr rfl fun k hk => ?_
    obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hk').1 hkj]

theorem entry_middle_cross (N : Fin n → List (Fin n)) (w : Rows n p) (i j : Fin p)
    (h : ∀ u v, w (.inr i) u * w (.inr j) v = w (.inr i) v * w (.inr j) u)
    (a : Fin n) :
    entry N w (.inr i) a = entry N w (.inr j) a := by
  by_cases he : i = j
  · rw [he]
  unfold entry
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (permuteMiddle (n := n) (Equiv.swap i j)) _ _ fun f => ?_
  have hp : imageOf x y (permuteMiddle (Equiv.swap i j) f) (.inr j) =
      imageOf x y f (.inr i) := congrArg f (Equiv.swap_apply_right i j)
  rw [hp,summand_permute N w x y f (Equiv.swap i j) (monomial_swap w i j he h x y f)]

theorem entry_middle_eq (N : Fin n → List (Fin n)) (w : Rows n p) (i j : Fin p)
    (h : w (.inr i) = w (.inr j)) (a : Fin n) :
    entry N w (.inr i) a = entry N w (.inr j) a := by
  refine entry_middle_cross N w i j ?_ a
  intro u v
  rw [h,mul_comm]

end DyadicRank.Sieve.Pinned
