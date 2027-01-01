import MathProofs.HasseJump.AnchorArithmetic
import MathProofs.HasseTreedepth.Matrices
import Mathlib.FieldTheory.Finite.Basic

/-! # A direct Chinese remainder sum for a list of prime tags

The quotient by a tag is the product of all other tags. Its (p-1)st
power is one at that tag and zero everywhere else. The final reduction
also handles the empty list, whose product is one.
-/

namespace HasseJump.AnchorOrder.Arithmetic
open Finset

variable {k : ℕ}

theorem prod_indices (f : Fin k → ℕ) :
    ((List.finRange k).map f).prod = ∏ i, f i := by
  rw [← List.prod_toFinset f (List.nodup_finRange k)]
  congr 1
  ext i
  simp

theorem modulus_eq {p : ℕ} (hp : 0 < p) : modulus p = p := by
  unfold modulus
  omega

theorem mass_indices (p r : Fin k → ℕ) :
    mass ((List.finRange k).map fun i => (p i,r i)) = ∏ i, p i := by
  rw [mass,List.map_map]
  exact prod_indices p

private theorem cofactor (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (i : Fin k) :
    (∏ j, p j) / p i = ∏ j ∈ univ.erase i, p j := by
  rw [← mul_prod_erase _ p (mem_univ i),Nat.mul_div_cancel_left _ (hp i).pos]

private theorem at_tag (p r : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (inj : Function.Injective p) (i : Fin k) :
    (∑ j, term (∏ a, p a) (p j,r j)) % p i = r i % p i := by
  letI : Fact (p i).Prime := ⟨hp i⟩
  have ne : ((∏ j ∈ univ.erase i, p j : ℕ) : ZMod (p i)) ≠ 0 := by
    rw [Nat.cast_prod]
    refine prod_ne_zero_iff.mpr fun j hj h => (mem_erase.mp hj).1 ?_
    exact (inj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h))).symm
  have eq : ((∑ j, term (∏ a, p a) (p j,r j) : ℕ) : ZMod (p i)) = (r i : ZMod (p i)) := by
    rw [Nat.cast_sum,sum_eq_single_of_mem i (mem_univ _)]
    · change ((((∏ a, p a) / p i)^(p i-1) * r i : ℕ) : ZMod (p i)) = _
      rw [Nat.cast_mul,Nat.cast_pow,cofactor p hp,ZMod.pow_card_sub_one_eq_one ne,one_mul]
    · intro j _ hji
      have dvd : p i ∣ ∏ a ∈ univ.erase j, p a :=
        dvd_prod_of_mem p (mem_erase.mpr ⟨Ne.symm hji,mem_univ _⟩)
      have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
      have pos := (hp j).two_le
      simp only [term,cofactor p hp,Nat.cast_mul,Nat.cast_pow,zero,
        zero_pow (show p j - 1 ≠ 0 by omega),zero_mul]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val eq

theorem join_spec (p r : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (inj : Function.Injective p) :
    let a := join ((List.finRange k).map fun i => (p i,r i))
    a < ∏ j, p j ∧ ∀ i, a % p i = r i % p i := by
  have pos : 0 < ∏ j, p j := prod_pos fun j _ => (hp j).pos
  dsimp only
  rw [join,mass_indices,List.map_map]
  refine ⟨Nat.mod_lt _ pos,fun i => ?_⟩
  rw [Nat.mod_mod_of_dvd _ (dvd_prod_of_mem p (mem_univ i))]
  have eq := at_tag p r hp inj i
  rw [HasseTreedepth.FinEnum.sum_univ_eq,HasseTreedepth.FinEnum.toList_fin] at eq
  exact eq

end HasseJump.AnchorOrder.Arithmetic
