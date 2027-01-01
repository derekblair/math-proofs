import MathProofs.DyadicRank.MomentJointAuto

/-! A second universal row makes every remaining vertex have
one colour. Each punctured trial then keeps the original writer. -/
noncomputable section
namespace DyadicRank.MomentJoint
open MomentTrial (Colour)
open MomentScout (score)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p : ℕ} {N : Input n} {u v : Fin n} {f : Colour n}

theorem whole (hn : ∀ x, x ∉ N x) (hc : Closed N u f)
    (hv : Universal N v) (hne : v ≠ u) : part N u f (f v) = N := by
  have same (x : Fin n) (hx : x ≠ u) : f x = f v := by
    by_cases he : x = v
    · rw [he]
    · exact (hc _ _ (hv x he) hne hx).symm
  funext x
  unfold part
  apply List.filter_eq_self.mpr
  intro y hy
  apply decide_eq_true
  by_cases hx : x = u
  · have hz : y ≠ u := fun he => hn x ((he.trans hx.symm) ▸ hy)
    rw [edge,ite_eq_left hx,same y hz]
  · rw [edge,ite_eq_right hx,same x hx]

theorem rival (hn : ∀ x, x ∉ N x) (hv : Universal N v) (hne : v ≠ u)
    (o : Order (Fin n)) (M : ℕ) (w : Rows n p) : choice o N u M w = none := by
  have he := whole hn (colour_closed N u 2) hv hne
  have hb : score o N M w ≤ bid o N u (colour N u 2) M w := by
    unfold bid
    cases h : colour N u 2 v <;> rw [h] at he <;> rw [he] <;> omega
  simp only [choice,ite_eq_right (not_lt.mpr hb)]

def Two (N : Input n) := ∃ x y, x ≠ y ∧ Universal N x ∧ Universal N y

theorem second (ht : Two N) (u : Fin n) : ∃ v, Universal N v ∧ v ≠ u := by
  obtain ⟨x,y,h,hx,hy⟩ := ht
  by_cases he : x = u
  · exact ⟨y,hy,fun g => h (he.trans g.symm)⟩
  · exact ⟨x,hx,he⟩

theorem unchanged (hn : ∀ x, x ∉ N x) (ht : Two N)
    (o : Order (Fin n)) (M : ℕ) (w : Rows n p) :
    selected o N M w = MomentFive.units o N M w ∧ demand o N M w = MomentFive.request o N M w := by
  cases h : findHub N with
  | none =>
    obtain ⟨x,_,_,hx,_⟩ := ht
    exact ((missing hn).mp h x hx).elim
  | some u =>
    obtain ⟨v,hv,he⟩ := second ht u
    simp only [selected,demand,h,coefficient_eq,request,rival hn hv he o M w,and_self]

end DyadicRank.MomentJoint
