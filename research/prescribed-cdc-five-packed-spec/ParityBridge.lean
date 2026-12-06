import FluxSemantics
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace MarkedTreeCut
universe u v
variable {L : Type u} {C : Type v} [Fintype L] [DecidableEq L] [AddCommGroup C]

/-- A rooted profile carries exactly its stem value in total. -/
theorem flux_sum_eq_stem {x : Branch L} {c : C} {f : L → C}
    (h : Flow x c f) : (∑ i, f i) = c := by
  induction h with
  | leaf i _ => simp [pointFlux]
  | @fork a b j k f g ha hb hnk ia ib =>
    change (∑ i, (f i+g i)) = j+k
    rw [Finset.sum_add_distrib, ia, ib]

theorem demand_is_balanced (htwo : ∀ c : C, c+c=0)
    {x y : Branch L} {c : C} {d : L → C} (h : ProfileFits x y c d) :
    (∑ i,d i) = 0 := by
  obtain ⟨f,g,hf,hg,rfl⟩ := h
  change (∑ i, (f i+g i)) = 0
  rw [Finset.sum_add_distrib,flux_sum_eq_stem hf,flux_sum_eq_stem hg,htwo c]

/-- The sum-prescribed functions on n+1 marks are in bijection with
the first n free values. Used for the 4 free mark positions in each
coordinate of the normalized 256-point profile. -/
def prescribedFluxEquiv (n : Nat) (a : C) :
    {f : Fin (n+1) → C // (∑ i,f i) = a} ≃ (Fin n → C) where
  toFun f := Fin.init f.val
  invFun g := ⟨Fin.snoc g (a - ∑ i,g i), by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [add_comm,sub_add_cancel]⟩
  left_inv f := by
    apply Subtype.ext
    have h := f.property
    rw [Fin.sum_univ_castSucc] at h
    have hl : a - (∑ i : Fin n, f.val i.castSucc) = f.val (Fin.last n) := by
      calc
        _ = ((∑ i : Fin n, f.val i.castSucc) + f.val (Fin.last n)) -
            (∑ i : Fin n, f.val i.castSucc) := congrArg (fun x => x - _) h.symm
        _ = _ := by rw [add_comm,add_sub_cancel_right]
    change Fin.snoc (Fin.init f.val) (a-(∑ i : Fin n, f.val i.castSucc)) = f.val
    rw [hl,Fin.snoc_init_self]
  right_inv g := by
    funext i
    simpa only [Fin.init] using (@Fin.snoc_castSucc n (fun _ : Fin (n + 1) => C) (a - ∑ j, g j) g i)

#print axioms flux_sum_eq_stem
#print axioms demand_is_balanced
#print axioms prescribedFluxEquiv

end MarkedTreeCut
