import MathProofs.PolyspacePoset.StackProcess
import MathProofs.PolyspacePoset.ScaleRecovery

/-! A list of positive factors is sent in unary with a zero
terminator. Each iteration consumes one field, reusing the same
fixed-width accumulator. Only the final product need fit. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
namespace Division
open Volume

def rawFactors (xs : List ℕ) := xs.flatMap putNat
def foldFactors := Prog.loop highDim (.seq factor (.seq (changeCount .pop .keep)
  (.seq (.loop highDim (changeCount .keep .pop)) (changeCount .keep .pop))))

theorem skip_unary (k : ℕ) (u v a : Strip) :
    Runs (.seq (.loop highDim (changeCount .keep .pop)) (changeCount .keep .pop))
      (desk u v [] [] [] [] (putNat k++a)) (desk u v [] [] [] [] a) (2*k+2) := by
  suffices h : Runs (.loop highDim (changeCount .keep .pop))
      (desk u v [] [] [] [] (putNat k++a)) (desk u v [] [] [] [] (false::a)) (2*k+1) by
    rw [show 2*k+2 = 2*k+1+1 by omega]
    exact Runs.seq h (count_step _ _ _ _ _ _)
  induction k with
  | zero => exact Runs.exitLoop rfl
  | succ k ih =>
    rw [put_succ,List.cons_append,show 2*(k+1)+1 = 1+1+(2*k+1) by omega]
    exact Runs.again rfl (count_step _ _ _ _ _ _) ih

def foldCost (d l : ℕ) := l*(9*d+14)+1

theorem fold_factors (d : ℕ) (xs : List ℕ) (pos : 0 < xs.prod) (x : ℕ) (v a : Strip) :
    Runs foldFactors (desk (binary d x) v [] [] [] [] (rawFactors xs++false::a))
      (desk (binary d (xs.prod*x)) v [] [] [] [] (false::a))
      (foldCost d (rawFactors xs).length) := by
  induction xs generalizing x with
  | nil =>
    rw [List.prod_nil,one_mul,show foldCost d (rawFactors []).length = 1 by simp [foldCost,rawFactors]]
    exact Runs.exitLoop rfl
  | cons k xs ih =>
    rw [List.prod_cons] at pos
    have hk := Nat.pos_of_mul_pos_left pos
    have ht := Nat.pos_of_mul_pos_right pos
    cases k with
    | zero => omega
    | succ k =>
      let z := rawFactors xs++false::a
      have g := Runs.seq (factor_run d x k v [] z)
        (Runs.seq (count_step _ _ _ _ .pop .keep) (skip_unary k _ _ _))
      have e : rawFactors ((k+1)::xs) = putNat (k+1)++rawFactors xs := rfl
      rw [e,List.append_assoc,List.prod_cons,Nat.mul_comm (k+1),Nat.mul_assoc]
      apply (Runs.again (g := highDim) rfl g (ih hk ((k+1)*x))).more
      rw [List.length_append,nat_len]
      unfold foldCost factorTime
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]
      omega

end Division

end PolyspacePoset.Store.Physical.Builder
