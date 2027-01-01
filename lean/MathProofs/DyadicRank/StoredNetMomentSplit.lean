import MathProofs.DyadicRank.StoredBuildBodySize

/-! A feature index is a base-R word, with one digit per role in
its half. Placing the endpoint weight on the first half suffices. -/
noncomputable section
namespace DyadicRank.StoredNet.Moment
open Finset
variable {K : Type} [CommRing K] {p R k l : ℕ}

def front (h : k+l = p) (i : Fin k) : Fin p := Fin.cast h (Fin.castAdd l i)
def back (h : k+l = p) (i : Fin l) : Fin p := Fin.cast h (Fin.natAdd k i)

def digits (i : Fin (R^k)) : Fin k → Fin R := finFunctionFinEquiv.symm i

def feature (a : Fin k → Fin p) (f : Fin p → Fin R → K) (i : Fin (R^k)) :=
  ∏ r, f (a r) (digits i r)

theorem feature_sum (a : Fin k → Fin p) (f g : Fin p → Fin R → K) :
    (∑ i, feature a f i * feature a g i) = ∏ r, ∑ j, f (a r) j * g (a r) j := by
  rw [Fintype.prod_sum]
  simp only [feature,prod_mul_distrib]
  exact (finFunctionFinEquiv (n := k) (m := R)).symm.sum_comp
    (fun d => (∏ r, f (a r) (d r)) * ∏ r, g (a r) (d r))

def termAt (h : k+l = p) (u : K) (f : Fin p → Fin R → K)
    (i : Fin (R^k)) (j : Fin (R^l)) :=
  u * feature (front h) f i * feature (back h) f j

theorem contract (h : k+l = p) (u v : K) (f g : Fin p → Fin R → K) :
    (∑ i, ∑ j, termAt h u f i j * termAt h v g i j) =
      u*v * ∏ r, ∑ z, f r z * g r z := by
  calc
    _ = ∑ i, (u*v * (feature (front h) f i * feature (front h) g i)) *
        ∑ j, feature (back h) f j * feature (back h) g j := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by unfold termAt; ring
    _ = _ := by
      rw [← sum_mul,← mul_sum,mul_assoc (u*v),feature_sum,feature_sum]
      let w := fun r => ∑ z, f r z * g r z
      exact congrArg (u*v * ·) ((Fin.prod_univ_add (a := k) (b := l) (fun i => w (Fin.cast h i))).symm.trans
        (Fin.prod_congr' w h))

end DyadicRank.StoredNet.Moment
