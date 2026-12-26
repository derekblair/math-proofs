import Lean

namespace CutTenSignedUnsigned

/-- Finitely many sites split by sign and character. The four counts are:
    positive/positive, positive/negative, negative/positive, negative/negative. -/
theorem overlapCounts (a b c d : Nat) :
    let m := a + b + c + d
    let h := b + d
    let k := c + d
    let r := d
    let u := (a : Int) - b + c - d
    let v := (a : Int) - b - c + d
    max 0 (k - (m - h)) ≤ r ∧ r ≤ min k h ∧
      (m : Int) - u = 2 * (h : Int) ∧
      v = u - 2 * (k : Int) + 4 * (r : Int) ∧
      v % 3 = (u - 2 * (k : Int) + 4 * (r : Int)) % 3 := by
  dsimp
  omega

def zeros (s v : Fin 3) : Nat :=
  (if (s.val + v.val) % 3 = 0 then 1 else 0) +
  (if (s.val + 3 - v.val) % 3 = 0 then 1 else 0)

theorem zerosPair :
    ∀ s v : Fin 3, zeros s v =
      if s = 0 then (if v = 0 then 2 else 0)
      else (if v = 0 then 0 else 1) := by decide

def oddCoeff (i : Fin 3) : Int := 4 * (i.val : Int) - 3
def evenCoeff (i : Fin 7) : Int := 2 * (i.val : Int) - 6
def fits (k a b c d : Int) : Prop :=
  (a + b + c + d).natAbs ≤ k.toNat ∧
  (a - b + c - d).natAbs ≤ k.toNat ∧
  (a + b - c - d).natAbs ≤ k.toNat ∧
  (a - b - c + d).natAbs ≤ k.toNat

instance (k a b c d : Int) : Decidable (fits k a b c d) := by
  unfold fits
  infer_instance

/-- Exactly ten unsigned cell tuples at the short coefficient of magnitude six. -/
theorem heavyDirection :
    ∀ a b c : Fin 3, ∀ d : Fin 7,
      fits 5 (oddCoeff a) (oddCoeff b) (oddCoeff c) (evenCoeff d) ↔
        (a = 1 ∧ b = 1 ∧ c = 1 ∧ 1 ≤ d.val ∧ d.val ≤ 4) ∨
        (((a = 0 ∧ b = 1 ∧ c = 1) ∨
          (a = 1 ∧ b = 0 ∧ c = 1) ∨
          (a = 1 ∧ b = 1 ∧ c = 0)) ∧ (d = 3 ∨ d = 4)) := by decide

#print axioms heavyDirection
#print axioms overlapCounts
#print axioms zerosPair

end CutTenSignedUnsigned
