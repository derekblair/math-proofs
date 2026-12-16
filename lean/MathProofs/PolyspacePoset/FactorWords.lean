import MathProofs.PolyspacePoset.FactorSpool

/-! Construct both cross products without division. The first
word is saved high bit first. A second pass creates the unit
accumulator for the other product with exactly the same width. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
namespace Division
open Volume

def seedWord := Prog.seq
  (.loop highDim (action (.push false) .keep .keep .keep .keep .keep .pop))
  (action (.push true) .keep .keep .keep .keep .keep .pop)

theorem seed_run (d : ℕ) (a : Strip) :
    Runs seedWord (desk [] [] [] [] [] [] (putNat d++a))
      (desk (binary (d+1) 1) [] [] [] [] [] a) (2*d+2) := by
  suffices h : ∀ u : Strip, Runs
      (.loop highDim (action (.push false) .keep .keep .keep .keep .keep .pop))
      (desk u [] [] [] [] [] (putNat d++a))
      (desk (List.replicate d false++u) [] [] [] [] [] (false::a)) (2*d+1) by
    have g := h []
    rw [List.append_nil] at g
    rw [binary,show 1/2 = 0 from rfl,blank_bits,show 2*d+2 = 2*d+1+1 by omega]
    exact Runs.seq g (action_run _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  induction d with
  | zero => exact fun _ => Runs.exitLoop rfl
  | succ d ih =>
    intro u
    rw [put_succ,List.cons_append,List.replicate_succ',List.append_assoc,List.singleton_append,
      show 2*(d+1)+1 = 1+1+(2*d+1) by omega]
    exact Runs.again rfl (action_run _ _ _ _ _ _ _ _ _ _ _ _ _ _) (ih _)

def bothWords := Prog.seq seedWord (.seq foldFactors (.seq makeOne foldFactors))
def factorInput (d : ℕ) (l r : List ℕ) :=
  putNat d++(rawFactors l++false::(rawFactors r++[false]))

theorem both_words (d : ℕ) (l r : List ℕ) (hl : 0 < l.prod) (hr : 0 < r.prod) :
    Runs bothWords (desk [] [] [] [] [] [] (factorInput d l r))
      (desk (binary (d+1) r.prod) (binary (d+1) l.prod).reverse [] [] [] [] [false])
      (2*d+2+(foldCost (d+1) (rawFactors l).length+
        (4*d+6+foldCost (d+1) (rawFactors r).length))) := by
  have a := fold_factors (d+1) l hl 1 [] (rawFactors r++[false])
  have b := fold_factors (d+1) r hr 1 (binary (d+1) l.prod).reverse []
  rw [mul_one] at a b
  exact Runs.seq (seed_run d _) (Runs.seq a (Runs.seq (make_one d _ _ _) b))

end Division

end PolyspacePoset.Store.Physical.Builder
