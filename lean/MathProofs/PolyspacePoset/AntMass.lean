import MathProofs.PolyspacePoset.Alternatives

/-! Keep one crossing edge when combining two antichain enumerators.
Deleting its endpoint bounds the weight that misses the edge. -/

namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]

def zeta (X : Finset α) : ℚ := ∑ S ∈ X.powerset, antWeight S

omit [DecidableEq α] in
theorem zeta_nn (X : Finset α) : 0 ≤ zeta X :=
  sum_nonneg fun _ _ => antWeight_nonneg _

variable {X Y : Finset α} {a b : α}

def mark (a : α) (S : Finset α) : ℚ := if a ∈ S then antWeight S else 0

theorem marked (X : Finset α) (a : α) :
    (∑ S ∈ X.powerset, mark a S) = zeta X - zeta (X.erase a) := by
  have e : (X.erase a).powerset = X.powerset.filter (fun S => a ∉ S) := by
    ext S
    simp only [mem_powerset,mem_filter]
    exact subset_erase
  unfold zeta
  rw [e,sum_filter,← sum_sub_distrib]
  exact sum_congr rfl fun S _ => by by_cases h : a ∈ S <;> simp [mark,h]

omit [PartialOrder α] [DecidableLT α] in
/-- Project a subset onto two disjoint blocks. -/
theorem split_sum (X Y : Finset α) (f : Finset α → ℚ)
    (g : Finset α → Finset α → ℚ)
    (nn : ∀ S T, 0 ≤ g S T)
    (bound : ∀ S ⊆ X, ∀ T ⊆ Y, f (S ∪ T) ≤ g S T) :
    (∑ U ∈ (X ∪ Y).powerset, f U) ≤ ∑ S ∈ X.powerset, ∑ T ∈ Y.powerset, g S T := by
  have cover (U : Finset α) (h : U ∈ (X ∪ Y).powerset) :
      (U ∩ X) ∪ (U ∩ Y) = U := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp h)]
  rw [← sum_product']
  refine sum_le_sum_of_injOn (fun U => (U ∩ X,U ∩ Y)) ?_ ?_ ?_ ?_
  · intro U hu V hv e
    exact (cover U hu).symm.trans ((congrArg (fun p : Finset α × Finset α => p.1 ∪ p.2)
      e).trans (cover V hv))
  · intro p hp
    obtain ⟨U,_,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro U hu
    have k := bound (U ∩ X) inter_subset_right (U ∩ Y) inter_subset_right
    rwa [cover U hu] at k
  · exact fun p _ _ => nn _ _

theorem ant_mul (hd : Disjoint X Y) : antWeight (X ∪ Y) ≤ antWeight X * antWeight Y := by
  unfold antWeight
  split
  next h =>
    have hx : ∀ x ∈ X, ∀ y ∈ X, ¬x < y :=
      fun _ u _ v => h _ (mem_union_left _ u) _ (mem_union_left _ v)
    have hy : ∀ x ∈ Y, ∀ y ∈ Y, ¬x < y :=
      fun _ u _ v => h _ (mem_union_right _ u) _ (mem_union_right _ v)
    rw [ite_eq_left hx,ite_eq_left hy,card_union_of_disjoint hd,pow_add]
  next => exact mul_nonneg (antWeight_nonneg _) (antWeight_nonneg _)

theorem zeta_mul (hd : Disjoint X Y) : zeta (X ∪ Y) ≤ zeta X * zeta Y := by
  unfold zeta
  simp only [sum_mul]
  simp only [mul_sum]
  exact split_sum X Y antWeight (fun S T => antWeight S * antWeight T) (fun _ _ => mul_nonneg (antWeight_nonneg _) (antWeight_nonneg _))
    (fun _ h _ k => ant_mul (hd.mono h k))

theorem zeta_penalty (hd : Disjoint X Y) (link : a < b ∨ b < a) :
    zeta (X ∪ Y) ≤ zeta X * zeta Y -
      (zeta X - zeta (X.erase a)) * (zeta Y - zeta (Y.erase b)) := by
  rw [← marked,← marked]
  unfold zeta
  simp only [sum_mul]
  simp only [mul_sum,← sum_sub_distrib]
  refine split_sum X Y antWeight (fun S T => antWeight S * antWeight T - mark a S * mark b T) ?_ ?_
  · intro S T
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ T <;>
      simp [mark,ha,hb,mul_nonneg (antWeight_nonneg S) (antWeight_nonneg T)]
  intro S hs T ht
  have h := ant_mul (hd.mono hs ht)
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ T
    · have bad : antWeight (S ∪ T) = 0 := by
        unfold antWeight
        apply ite_eq_right
        intro e
        exact link.elim (e _ (mem_union_left T ha) _ (mem_union_right S hb))
          (e _ (mem_union_right S hb) _ (mem_union_left T ha))
      simp [bad,mark,ha,hb]
    · simpa [mark,hb] using h
  · simpa [mark,ha] using h

theorem zeta_link (hd : Disjoint X Y) (link : a < b ∨ b < a)
    {u v p q : ℚ} (hx : zeta X ≤ u) (hy : zeta Y ≤ v)
    (hp : zeta (X.erase a) ≤ p) (hq : zeta (Y.erase b) ≤ q)
    (pu : p ≤ u) (qv : q ≤ v) :
    zeta (X ∪ Y) ≤ u*v - (u-p)*(v-q) := by
  apply (zeta_penalty hd link).trans
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (zeta_nn (Y.erase b)),
    mul_nonneg (sub_nonneg.mpr hy) (zeta_nn (X.erase a)),
    mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr qv),
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr pu),
    mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]

end PolyspacePoset.Volume
