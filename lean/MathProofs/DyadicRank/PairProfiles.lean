import MathProofs.DyadicRank.PairBounds
import MathProofs.DyadicRank.Raw

/-! Differentiate the host formula once for all roles, without dividing
by an input weight. Each assignment uses each role exactly once. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Finset TrivSqZeroExt
open scoped Classical
variable {n p : ℕ} {R : Type} [CommRing R]

theorem labels_product (v : Role p × Fin n → R) (x y : Fin n) (f : Fin p → Fin n) :
    (∏ j ∈ Raw.labels (imageOf x y f), v j) =
      v (.inl false,x) * v (.inl true,y) * ∏ i, v (.inr i,f i) := by
  rw [Raw.labels_prod,Fintype.prod_sum_type,Fintype.prod_bool]
  simp only [imageOf] <;> ring

theorem term_jet (N : Fin n → List (Fin n)) (v : Role p × Fin n → R)
    (s : Role p) (a x y : Fin n) (f : Fin p → Fin n) :
    (term N (Tape.jet v (Tape.mark v (s,a))) x y f).snd =
      if imageOf x y f s = a then term N v x y f else 0 := by
  have h := Tape.jet_product v (s,a) (Raw.labels (imageOf x y f))
  rw [Raw.labels_mem,labels_product,labels_product] at h
  by_cases hxy : x ≠ y
  · by_cases hf : Function.Injective f ∧ ∀ i, f i ∈ allowed N x y
    · simpa only [term,ite_eq_left hxy,ite_eq_left hf] using h
    · simp [term,hxy,hf]
  · simp [term,hxy]

def weights (R : Type) [CommRing R] (w : Rows n p) (j : Role p × Fin n) : R :=
  (w j.1 j.2 : R)

theorem term_cast (N : Fin n → List (Fin n)) (w : Rows n p) (x y : Fin n)
    (f : Fin p → Fin n) :
    term N (weights R w) x y f = (summand N w x y f : R) := by
  simp only [term,mem_allowed,summand,monomial,weights]
  split_ifs <;> simp

/-- The field sweep also works over the integers. Its charge counts
the forward and reverse ring operations before the final scalings. -/
theorem all_entries (N : Fin n → List (Fin n)) (w : Rows n p) (s : Role p) (a : Fin n) :
    ((circuit N p).all (weights R w)).1 (s,a) = (entry N w s a : R) := by
  rw [Tape.Formula.all_eq,value_circuit,entry]
  simp only [snd_sum,term_jet,term_cast,Int.cast_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun f _ => ?_
  split <;> simp

theorem integer_entries (N : Fin n → List (Fin n)) (w : Rows n p) :
    ((circuit N p).all (weights ℤ w)).1 = (fun j => entry N w j.1 j.2) := by
  funext j
  simpa using all_entries (R := ℤ) N w j.1 j.2

end DyadicRank.Sieve.Pinned
