import MathProofs.PooledExposure.Model
import MathProofs.PooledExposure.Rank

/-!
# The one-word dealer and local reconstruction
-/

noncomputable section
namespace PooledExposure
open Polynomial Finset
open scoped Classical

variable {J E F : Type} [Fintype J] [Field E] [Field F] [Algebra E F]
  {p : Plan J} {B : ℕ}

/-- The field configuration is specified by points and a minimal polynomial
degree. In particular there is no rank or interpolation assumption. -/
structure Parameters (p : Plan J) (B : ℕ) (E F : Type) [Field E] [Field F] [Algebra E F] where
  β : J → E
  α : Shares p E
  distinct : Function.Injective β
  localDistinct : ∀ j, Function.Injective (α j)
  nonzero : ∀ j i, α j i ≠ 0
  x : F
  x_ne : x ≠ 0
  degree : ∀ e : J → ℕ, (∀ j, e j ≤ p.k j) → ∑ j, e j = words p B →
    width e p.k < (minpoly E x).natDegree

abbrev Seed (p : Plan J) (B : ℕ) (F : Type) := Fin (words p B) → F

namespace Parameters

variable (c : Parameters p B E F)

def point (j : J) (i : Fin (p.n j)) : F := algebraMap E F (c.α j i)

lemma point_inj (j : J) : Function.Injective (c.point j) :=
  (algebraMap E F).injective.comp (c.localDistinct j)

lemma point_ne (j : J) (i : Fin (p.n j)) : c.point j i ≠ 0 :=
  (map_ne_zero_iff (algebraMap E F) (algebraMap E F).injective).mpr (c.nonzero j i)

def poly (s : J → F) (v : Seed p B F) (j : J) : F[X] :=
  C (s j) + ∑ d : Fin (p.k j),
    C (c.x ^ d.val * jet (algebraMap E F (c.β j)) v d.val) * X ^ (d.val + 1)

def deal (s : J → F) (v : Seed p B F) : Shares p F :=
  fun j i => (c.poly s v j).eval (c.point j i)

lemma formula (s : J → F) (v : Seed p B F) (j : J) (i : Fin (p.n j)) :
    c.deal s v j i = s j + ∑ d : Fin (p.k j),
      c.x ^ d.val * c.point j i ^ (d.val+1) * jet (algebraMap E F (c.β j)) v d.val := by
  simp only [deal, poly, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X]
  congr 1
  exact sum_congr rfl fun _ _ => mul_right_comm ..

@[simp] lemma origin (s : J → F) (v : Seed p B F) (j : J) :
    (c.poly s v j).eval 0 = s j := by
  simp [poly, eval_finsetSum]

lemma degree_le (s : J → F) (v : Seed p B F) (j : J) :
    (c.poly s v j).natDegree ≤ p.k j := by
  apply natDegree_add_le_of_degree_le
  · simp
  · refine natDegree_sum_le_of_forall_le _ _ fun d _ => (natDegree_C_mul_le ..).trans ?_
    rw [natDegree_X_pow]
    exact d.isLt

lemma identify (s : J → F) (v : Seed p B F) (j : J) (q : F[X])
    (hq : q.natDegree ≤ p.k j) (U : Finset F) (hu : p.k j < U.card)
    (he : ∀ z ∈ U, (c.poly s v j).eval z = q.eval z) :
    c.poly s v j = q := by
  apply sub_eq_zero.mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun z : U => z.val)
    Subtype.val_injective (fun z => ?_) ?_
  · rw [eval_sub, he z z.property, sub_self]
  · rw [Fintype.card_coe]
    exact (natDegree_sub_le ..).trans_lt ((max_le (c.degree_le s v j) hq).trans_lt hu)

theorem recovers : Recovers p c.deal := by
  intro s t v w j T ht he
  have hp := c.identify s v j (c.poly t w j) (c.degree_le t w j) (T.image (c.point j))
    (by rwa [card_image_of_injective _ (c.point_inj j)]) (by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact he i hi)
  simpa only [origin] using congrArg (eval (0 : F)) hp

/-- The local polynomial is unique given the constant and k prior values. -/
theorem interpolate (s : J → F) (v : Seed p B F) (j : J) (T : Finset (Fin (p.n j)))
    (q : F[X]) (hq : q.natDegree ≤ p.k j) (ho : q.eval 0 = s j) (ht : p.k j ≤ T.card)
    (he : ∀ i ∈ T, c.deal s v j i = q.eval (c.point j i)) :
    c.poly s v j = q := by
  have hn : (0 : F) ∉ T.image (c.point j) := by
    intro h
    obtain ⟨i,_,h⟩ := mem_image.mp h
    exact c.point_ne j i h
  apply c.identify s v j q hq (insert 0 (T.image (c.point j)))
  · rw [card_insert_of_notMem hn, card_image_of_injective _ (c.point_inj j)]
    exact Nat.lt_succ_of_le ht
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · rw [ho, c.origin]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact he i hi

/-- With the constant fixed, k evaluations already determine all replies. -/
theorem determined (s t : J → F) (v w : Seed p B F) (j : J) (T : Finset (Fin (p.n j)))
    (hs : s j = t j) (ht : p.k j ≤ T.card)
    (he : ∀ i ∈ T, c.deal s v j i = c.deal t w j i) :
    c.deal s v j = c.deal t w j := by
  have hp := c.interpolate s v j T (c.poly t w j) (c.degree_le t w j)
    ((c.origin t w j).trans hs.symm) ht he
  funext i
  simp only [deal, hp]

end Parameters
end PooledExposure
