import MathProofs.PolyspacePoset.FactorBorrow

/-! A complete subroutine for comparing products. The initial
and final bank are blank. A true result is one unary symbol. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
namespace Division
open Volume

def finishBorrow := Prog.cond highDim (changeCount .keep .pop)
  (.seq (changeCount .keep .pop) (changeCount .keep (.push true)))

theorem finish_borrow (c : Bool) :
    Runs finishBorrow (desk [] [] [] [] [] [] [c])
      (desk [] [] [] [] [] [] (dimension (!c).toNat)) 3 := by
  cases c
  · exact Runs.no rfl (Runs.seq (count_step _ _ _ _ _ _) (count_step _ _ _ _ _ _))
  · exact (Runs.yes (g := highDim) rfl (count_step _ _ _ _ _ _)).more (by decide)

def compareFactors := Prog.seq bothWords (.seq alignLeft (.seq borrowScan finishBorrow))

def factorBudget (d l r : ℕ) := (2*d+2+(foldCost (d+1) l+
  (4*d+6+foldCost (d+1) r)))+(2*(d+1)+1+(6*(d+1)+1+3))

theorem spool_empty (a : Strip) : spool a = desk [] [] [] [] [] [] a := by
  have e : six [] [] [] [] [] [] = fun _ => [] := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl
  rw [desk,e]; rfl

theorem compare_factors (d : ℕ) (l r : List ℕ) (hl : 0 < l.prod) (hr : 0 < r.prod)
    (le : l.prod < 2^(d+1)) (re : r.prod < 2^(d+1)) :
    Runs compareFactors (spool (factorInput d l r)) (spool (dimension (decide (l.prod ≤ r.prod)).toNat))
      (factorBudget d (rawFactors l).length (rawFactors r).length) := by
  have a := align_left (binary (d+1) r.prod) (binary (d+1) l.prod).reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,binary_size] at a
  have e : (!(subtract (d+1) r.prod l.prod 0).out.2) = decide (l.prod ≤ r.prod) := by
    obtain ⟨w,u,_⟩ := subtract_spec re le (c := 0) (by decide)
    cases k : (subtract (d+1) r.prod l.prod 0).out.2 <;>
      rw [k] at u <;> simp only [ite_true,Bool.false_eq_true,ite_false,
        Bool.not_true,Bool.not_false] at u ⊢
    · exact (decide_eq_true (by omega)).symm
    · exact (decide_eq_false (by omega)).symm
  rw [spool_empty,spool_empty,← e]
  exact Runs.seq (both_words d l r hl hr) (Runs.seq a
    (Runs.seq (borrow_scan (d+1) r.prod l.prod false) (finish_borrow _)))

end Division

end PolyspacePoset.Store.Physical.Builder
