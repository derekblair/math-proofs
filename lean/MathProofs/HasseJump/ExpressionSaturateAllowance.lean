import MathProofs.HasseJump.ExpressionSaturatePeak
import MathProofs.HasseJump.ExpressionFromOrder

/-! # Charging the slot compiler to the colouring rows alone

Take a piece attaining the global palette. A certified piece pays a
constant. On every other piece there are at least k-1 profiles. One
extra factor k+1 then pays for a power with exponent k.
-/

namespace HasseJump.Clique.Search.Saturated.Local
open HasseTreedepth Param Slots.Syntax
open Profiles (width quotient)

def bulk (k : ℕ) := (k+1)^(k-1)

theorem bulk_le (d : Bool) (p : Poset) :
    bulk (width d p) ≤ (width d p+1)^(quotient p).code.N := by
  have := Profiles.width_le d p
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

private theorem full (d : Bool) (p : Poset) : bulk (width d p) ≤ Parts.peak d p := by
  rcases Parts.palette_mem d p with h | ⟨i,hi,e⟩
  · rw [h]
    exact (show bulk 1 ≤ 2 by decide).trans (le_maxList_of_mem List.mem_cons_self)
  · rw [← e]
    refine (bulk_le d _).trans (le_trans ?_ (Parts.work_le d p hi))
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

theorem certified (d : Bool) (p : Poset) (h : Woods.ready d p = true) :
    bulk (width d p) ≤ Two.ceiling 4 + 16 := by
  rcases Bool.or_eq_true_iff.mp h with test | other
  · have a := (full d p).trans ((Two.peak_le d p).trans ((Two.test_iff 4 0 p).mp test))
    rw [Two.reserve,pow_zero,mul_one] at a
    exact a.trans (Nat.le_add_right _ _)
  have low : width d p ≤ 3 := by
    rcases Bool.or_eq_true_iff.mp other with small | forest
    · have le := of_decide_eq_true small
      obtain ⟨k,t,ht,e⟩ := Two.discover_spec 4 0 d p
      rw [e] at le
      exact (((Profiles.original_spec d p).2.1 k).mp ⟨t,ht⟩).trans le
    · exact Woods.three p d forest
  refine le_trans ?_ (Nat.le_add_left 16 (Two.ceiling 4))
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ low) _).trans
    (Nat.pow_le_pow_right (show 0 < 4 by decide) (show width d p-1 ≤ 2 by omega))

theorem global_bulk (d : Bool) (p : Poset) :
    bulk (width d p) ≤ peak d p + (Two.ceiling 4 + 16) := by
  rcases Parts.palette_mem d p with h | ⟨i,hi,e⟩
  · rw [h]
    exact (show bulk 1 ≤ 16 by decide).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  rw [← e]
  cases a : Woods.ready d (Parts.part p i) with
  | true => exact (certified d _ a).trans (Nat.le_add_left _ _)
  | false =>
    have le := work_bound d p hi
    rw [work_eq,a,Bool.cond_false] at le
    exact (bulk_le d _).trans (le.trans (Nat.le_add_right _ _))

theorem compiler_bound {k j : ℕ} (pos : 0 < k) (le : j ≤ 2) :
    Compiler.allowance (4*k+j) ≤ ((k+1)^k)^144 + ((k+1)^k)^144 := by
  let m := 4*k+j
  have base : 4*m+2 ≤ (k+1)^6 := by
    rw [pow_succ]
    have a := Nat.pow_le_pow_left (show 2 ≤ k+1 by omega) 5
    refine le_trans ?_ (Nat.mul_le_mul_right _ a)
    unfold m
    change 4*(4*k+j)+2 ≤ 32*(k+1)
    omega
  have exp : 6*(4*m) ≤ k*144 := by unfold m; omega
  have top : (4*m+2)^(4*m) ≤ ((k+1)^k)^144 := by
    refine (Nat.pow_le_pow_left base _).trans ?_
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) exp
  unfold Compiler.allowance
  apply Nat.add_le_add
  · rw [← mul_pow]
    refine le_trans ?_ top
    rw [show (2*m+1)*2 = 4*m+2 by omega]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  · exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans top

theorem compiler_time (j : ℕ) (le : j ≤ 2) :
    PolyIn (fun p => Compiler.allowance (4*coverWidth p+j)) (budget false) := by
  have b : PolyIn (fun p => bulk (coverWidth p)) (budget false) := by
    refine (PolyIn.self.add (PolyIn.const (Two.ceiling 4 + 16))).mono fun p => ?_
    exact (global_bulk false p).trans (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  have k : PolyIn (fun p => coverWidth p+1) (budget false) := by
    refine (PolyIn.self.add (PolyIn.const 2)).mono fun p => ?_
    have h : coverWidth p ≤ p.code.N+1 := (Profiles.original_spec false p).1
    unfold budget
    omega
  have power : PolyIn (fun p => (coverWidth p+1)^coverWidth p) (budget false) := by
    refine (b.mul k).mono fun p => ?_
    have pos : 0 < coverWidth p := Parts.width_pos p false
    unfold bulk
    rw [← pow_succ,Nat.sub_add_cancel pos]
  have poly : PolyIn (fun z : ℕ => z^144) id := PolyBounded.id.pow 144
  have high := PolyIn.comp (f := fun p => (coverWidth p+1)^coverWidth p) poly power
  exact (high.add high).mono fun p => compiler_bound (Parts.width_pos p false) le

end HasseJump.Clique.Search.Saturated.Local
