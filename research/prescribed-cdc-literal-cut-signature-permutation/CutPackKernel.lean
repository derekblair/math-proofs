import TerminalMain
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
namespace TripodTerminal
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem pack_get_small_kernel (a : Array UInt8) (hs : ∀ j < 16, a[j]! ≤ 31)
    (i : Fin 16) : (pack a).get i = a[i.val]! := by
  have high (j b : Nat) (hj : j < 16) (hb : 5 ≤ b) : (a[j]!).toNat.testBit b = false := by
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le (show (a[j]!).toNat < 2^5 by
      have h := UInt8.le_iff_toNat_le.mp (hs j hj)
      change (a[j]!).toNat ≤ 31 at h
      omega) (Nat.pow_le_pow_right (by decide) hb)
  fin_cases i <;> simp [pack, Sig.get, List.range'] <;>
    apply UInt8.toNat_inj.mp <;>
    apply Nat.eq_of_testBit_eq <;>
    intro b <;>
    simp only [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64,
      UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      UInt8.toNat_or, UInt8.toNat_and, UInt8.toNat_shiftLeft,
      Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight] <;>
    norm_num [UInt64.toNat_ofNat, UInt8.toNat_ofNat, Nat.testBit_two_pow_sub_one] <;>
    rw [show Nat.testBit 31 b = decide (b < 5) from Nat.testBit_two_pow_sub_one 5 b] <;>
    by_cases h : b < 5 <;>
    simp (disch:=omega) only [high, decide_eq_false, decide_eq_true,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
      Bool.false_or, Bool.or_false]
#print axioms pack_get_small_kernel
end TripodTerminal
