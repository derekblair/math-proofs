import MathProofs.ATSPCore.RawPorts

/-! Variable-length two’s-complement fields. The sign is followed by the
low bits in little-endian order. Integer evaluation is a specification only. -/
namespace ATSPCore.Tape
open Circuit Meter
variable {V I J : Type} {b n k m : ℕ}

structure Signed where
  signBit : Bool
  low : List Bool

namespace Signed

def valueAux (s : Bool) : List Bool → ℤ
  | [] => if s then -1 else 0
  | h::t => 2*valueAux s t + h.toNat

def value (z : Signed) := valueAux z.signBit z.low
def read (z : Signed) (i : ℕ) := z.low[i]?.getD z.signBit

lemma fits_aux (s : Bool) (l : List Bool) : fits (valueAux s l) l.length := by
  induction l with
  | nil => cases s <;> simp [fits,valueAux]
  | cons a l ih =>
    unfold fits at *
    rw [List.length_cons,pow_succ,valueAux]
    cases a <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem bounded (z : Signed) (h : z.low.length ≤ b) : fits z.value b :=
  safe_larger (x := some z.value) (fits_aux z.signBit z.low) h

lemma digit_cons (a : Bool) (y : ℤ) (i : ℕ) :
    digit (2*y+a.toNat) (i+1) ↔ digit y i := by
  have e : tail (2*y+a.toNat) (i+1) = tail y i := by
    unfold tail
    rw [pow_succ',← Int.ediv_ediv_of_nonneg (by decide)]
    have h : (2*y+(a.toNat : ℤ))/2 = y := by
      cases a <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    rw [h]
  rw [digit,e,digit]

theorem correct (z : Signed) (i : ℕ) : z.read i = true ↔ digit z.value i := by
  obtain ⟨s,l⟩ := z
  unfold read value
  induction l generalizing i with
  | nil =>
    rw [Circuit.sign (fits_aux s []) (Nat.zero_le i)]
    cases s <;> simp [valueAux]
  | cons a l ih =>
    cases i with
    | zero => cases a <;> simp [valueAux,digit,tail]
    | succ i =>
      simp only [List.getElem?_cons_succ,valueAux,digit_cons]
      exact ih i

theorem represent (z : ℤ) (h : fits z b) :
    ∃ d : Signed, d.value = z ∧ d.low.length = b := by
  induction b generalizing z with
  | zero =>
    refine ⟨⟨decide (z < 0),[]⟩,?_,rfl⟩
    simp [fits] at h
    simp only [value,valueAux,decide_eq_true_eq]
    split <;> omega
  | succ b ih =>
    unfold fits at h
    rw [pow_succ] at h
    obtain ⟨d,e,g⟩ := ih (z/2) (by unfold fits; omega)
    refine ⟨⟨d.signBit,decide (z%2 = 1)::d.low⟩,?_,by simp [g]⟩
    change 2*d.value + ((decide (z%2 = 1)).toNat : ℤ) = _
    by_cases p : z%2 = 1 <;> simp [p,e] <;> omega

end Signed

abbrev Field := Option Signed

def fieldValue (x : Field) := (x.map Signed.value).getD 0
def fieldBit (x : Field) (i : ℕ) := (x.map (fun z => z.read i)).getD false

lemma field_correct (x : Field) (i : ℕ) : fieldBit x i = true ↔ digit (fieldValue x) i := by
  cases x with
  | none => exact iff_of_false (by simp [fieldBit]) (digit_zero _)
  | some z => exact z.correct i

end ATSPCore.Tape
