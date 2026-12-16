import MathProofs.PolyspacePoset.ResidueShift

/-! A column consumes exactly one multiplier bit. On a set bit
the program first adds the multiplicand to the accumulator. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
namespace Division
open Volume

def takeColumn := Prog.cond highDim
  (.seq (action .keep .keep .keep .keep .keep (.push false) .pop)
    (.seq addPass turnPair)) (changeCount .keep .pop)

theorem take_column (d x z : ℕ) (b : Bool) (a : Strip) :
    Runs takeColumn (desk (binary d x) [] (binary d z) [] [] [] (b::a))
      (desk (binary d x) [] (binary d (b.toNat*x+z)) [] [] [] a) (9*d+5) := by
  cases b with
  | false =>
    rw [Bool.toNat_false,Nat.zero_mul,Nat.zero_add]
    refine Runs.more (a := 1+1) (Runs.no rfl ?_) (by omega)
    exact action_run _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | true =>
    have h := add_pass d x z false [] [] [] [] a
    simp only [List.append_nil,Bool.toNat_false,Nat.add_zero] at h
    have r := Runs.seq h (turn_pair _ _ _ _ _ _ _ (by simp [binary_size]))
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse,binary_size] at r
    rw [Bool.toNat_true,Nat.one_mul,show 9*d+5 = 1+(1+(6*d+2+(3*d+1))) by omega]
    exact Runs.yes rfl (Runs.seq (action_run _ _ _ _ _ _ _ _ _ _ _ _ _ _) r)

def multiplyAdd := Prog.loop ⟨.dim,Option.isSome⟩ (.seq takeColumn shiftLeft)

theorem multiply_add (d k x y z : ℕ) (h : y < 2^k) :
    ∃ u : Strip, u.length = d ∧
      Runs multiplyAdd (desk (binary d x) [] (binary d z) [] [] [] (binary k y))
        (desk u [] (binary d (z+x*y)) [] [] [] []) (k*(13*d+12)+1) := by
  induction k generalizing x y z with
  | zero =>
    have e : y = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    rw [e,Nat.mul_zero,Nat.add_zero,Nat.zero_mul]
    exact ⟨_,binary_size ..,Runs.exitLoop rfl⟩
  | succ k ih =>
    rw [pow_succ'] at h
    obtain ⟨u,m,r⟩ := ih (2*x) (y/2) ((digit y).toNat*x+z) (by omega)
    have e : z+x*y = (digit y).toNat*x+z+(2*x)*(y/2) := by
      calc
        _ = z+x*(y%2+2*(y/2)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [digit_val]; ring
    rw [e,binary,Nat.succ_mul k,show k*(13*d+12)+(13*d+12)+1 =
      1+(9*d+5+(4*d+6))+(k*(13*d+12)+1) by omega]
    exact ⟨u,m,Runs.again rfl
      (Runs.seq (take_column d x z (digit y) _) (shift_left ..)) r⟩

end Division

end PolyspacePoset.Store.Physical.Builder
