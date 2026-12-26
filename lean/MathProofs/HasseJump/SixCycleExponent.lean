import MathProofs.HasseJump.SixCycleTime
import Mathlib.Data.Nat.Log

/-! # The conditional lower bound with an explicit binary exponent

Integer logarithms suffice. The small exponent condition compares every
fixed multiple against (w+1) floor(log₂(w+2)) on a tail. The threshold
can depend on the multiple, never on the input size.
-/

namespace HasseJump.SixCycle
open Finset HasseTreedepth Param

def SmallExponent (e : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∃ n : ℕ, ∀ w ≥ n, e w * d ≤ Nat.log 2 (w+2) * (w+1)

/-- Remove the multiplicative constant by testing twice the power. -/
theorem SmallFactor.eventual {f : ℕ → ℕ} (hf : SmallFactor f) (d : ℕ) :
    ∃ n : ℕ, ∀ w ≥ n, (f w + 1)^d ≤ (w+2)^(w+1) := by
  obtain ⟨C,h⟩ := hf (d*2)
  refine ⟨C,fun w hw => ?_⟩
  have big : C ≤ (w+2)^(w+1) := by
    calc
      C ≤ (w+2)^1 := by rw [pow_one]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,pow_two]
  exact (h w).trans (Nat.mul_le_mul_right _ big)

private theorem upper_log (w : ℕ) : w+2 ≤ 2^(Nat.log 2 (w+2)*2) := by
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w+2)
  have pos : Nat.log 2 (w+2) ≠ 0 := by
    intro hz
    rw [hz] at hi
    change w+2 < 2 at hi
    omega
  exact hi.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- A witnessing exponent is the binary length of f(w)+1. -/
theorem SmallFactor.bits {f : ℕ → ℕ} (hf : SmallFactor f) :
    SmallExponent (fun w => Nat.log 2 (f w + 1) + 1) := by
  intro d
  obtain ⟨n,h⟩ := (hf.affine 1 2).eventual (d*2)
  refine ⟨n,fun w hw => ?_⟩
  have lo : 2^(Nat.log 2 (f w + 1) + 1) ≤ 1 + 2 * f w + 1 := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show f w + 1 ≠ 0 by omega)
    omega
  have exp : (Nat.log 2 (f w + 1) + 1) * (d*2) ≤ Nat.log 2 (w+2) * 2 * (w+1) := by
    have cmp := (Nat.pow_le_pow_left lo (d*2)).trans
      ((h w hw).trans (Nat.pow_le_pow_left (upper_log w) (w+1)))
    rw [← pow_mul,← pow_mul] at cmp
    by_contra! lt
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge cmp
  nlinarith only [exp]

/-- For a small exponent the power test holds, with a finite prefix
absorbed into the constant. -/
theorem SmallExponent.factor {e : ℕ → ℕ} (he : SmallExponent e) :
    SmallFactor (fun w => 2^e w) := by
  intro d
  obtain ⟨n,h⟩ := he d
  let C : ℕ := (range n).sup fun w => (2^e w + 1)^d
  refine ⟨C + 2^d,fun w => ?_⟩
  by_cases hw : w < n
  · have pre : (2^e w + 1)^d ≤ C :=
      le_sup (f := fun i => (2^e i + 1)^d) (mem_range.mpr hw)
    have one : 1 ≤ (w+2)^(w+1) := Nat.one_le_pow _ _ (by omega)
    exact pre.trans ((Nat.le_add_right C (2^d)).trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (C + 2^d) one))
  · have pos : 1 ≤ (2 : ℕ)^e w := Nat.one_le_pow _ _ (by decide)
    have bound : (2^e w)^d ≤ (w+2)^(w+1) := by
      rw [← pow_mul]
      refine (Nat.pow_le_pow_right (by decide : 0 < 2) (h w (by omega))).trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
    calc
      (2^e w + 1)^d ≤ (2 * 2^e w)^d := Nat.pow_le_pow_left (by omega) d
      _ = 2^d * (2^e w)^d := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left _ _) bound

/-- Time 2^e(w) times a fixed polynomial in the input's vertex count. -/
def BinaryTime (M : CostModel) {α β : Type} [Code α] [Code β] (value : α → β)
    (size param : α → ℕ) : Prop :=
  ∃ (t : α → ℕ) (e : ℕ → ℕ) (c : ℕ), M.Runs value t ∧ SmallExponent e ∧
    ∀ x, t x ≤ 2^e (param x) * (size x + 1)^c

theorem fast_iff_binary (M : CostModel) {α β : Type} [Code α] [Code β] (value : α → β)
    (size param : α → ℕ) :
    Fast M value size param ↔ BinaryTime M value size param := by
  constructor
  · rintro ⟨t,f,c,run,hf,bound⟩
    refine ⟨t,_,c,run,hf.bits,fun x => (bound x).trans (Nat.mul_le_mul_right _ ?_)⟩
    exact (Nat.le_succ _).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (f (param x)+1)).le
  · rintro ⟨t,e,c,run,he,bound⟩
    exact ⟨t,_,c,run,he.factor,bound⟩

/-- The premise is a lower bound on DFVS. The conclusions concern both
the jump number and finding an optimum without a supplied value. -/
theorem binary_lower {M : CostModel}
    (source : ¬ BinaryTime M feedback Instance.n Instance.sourceWidth) :
    (¬ BinaryTime M jumpValue (fun p => p.val.code.N)
        (fun p => treewidth (HasseAdj p.val.code.rel))) ∧
    ∀ solve : ShortOrder → List ℕ, ReturnsOptimal solve →
      ¬ BinaryTime M solve (fun p => p.val.code.N) (fun p => treewidth (HasseAdj p.val.code.rel)) := by
  have no : ¬ FastFeedback M := fun h => source ((fast_iff_binary M _ _ _).mp h)
  constructor
  · exact fun h => jump_lower no ((fast_iff_binary M _ _ _).mpr h)
  · exact fun solve ok h => order_lower no ⟨solve,ok,(fast_iff_binary M _ _ _).mpr h⟩

end HasseJump.SixCycle
