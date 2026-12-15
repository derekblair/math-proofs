import MathProofs.DyadicRank.SmallPrimes
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-! Signed CRT on arbitrary valid moduli and a deterministic schedule
of small primes avoiding a specified nonzero denominator. -/
namespace DyadicRank

def shifted (B : ℕ) (u : (p : ℕ) → ZMod p) (p : ℕ) : ℕ := (u p + B).val

def signedCRT (ps : List ℕ) (co : ps.Pairwise Nat.Coprime)
    (B : ℕ) (u : (p : ℕ) → ZMod p) : ℤ :=
  ((Nat.chineseRemainderOfList (shifted B u) id ps co).val : ℤ) - B

/-- Shift the full interval [-B,B] into the least nonnegative CRT range.
The supplied values need only be correct on the moduli actually used. -/
theorem signedCRT_exact (ps : List ℕ) (co : ps.Pairwise Nat.Coprime)
    (hn : ∀ p ∈ ps, p ≠ 0) (B : ℕ) (hsize : 2 * B < ps.prod)
    (u : (p : ℕ) → ZMod p) (z : ℤ) (hb : |z| ≤ B)
    (hu : ∀ p ∈ ps, u p = (z : ZMod p)) : signedCRT ps co B u = z := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb
  let a := (z + B).toNat
  have ha : (a : ℤ) = z + B := Int.toNat_of_nonneg (by omega)
  have ha' : a < (ps.map id).prod := by rw [List.map_id]; omega
  have hh : ∀ p ∈ ps, a ≡ shifted B u p [MOD id p] := by
    intro p hp
    have he : (a : ZMod p) = (z : ZMod p) + B := by
      have e := congrArg (fun x : ℤ => (x : ZMod p)) ha
      simpa using e
    rw [shifted, hu p hp, ← he, ZMod.val_natCast]
    exact (Nat.mod_mod a p).symm
  have e := Nat.chineseRemainderOfList_modEq_unique (shifted B u) id ps co hh
  have hlt := Nat.chineseRemainderOfList_lt_prod (shifted B u) id ps co hn
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hlt] at e
  unfold signedCRT
  rw [← e]
  omega

def moduli (D B : ℕ) := primes D (Nat.clog 2 (2 * B + 1))

theorem moduli_spec (D B : ℕ) (hd : 0 < D) :
    (moduli D B).length = Nat.clog 2 (2 * B + 1) ∧
    (moduli D B).Pairwise Nat.Coprime ∧
    (∀ p ∈ moduli D B, p.Prime ∧ p.Coprime D) ∧ 2 * B < (moduli D B).prod := by
  obtain ⟨hl, hc, hp, hm⟩ := primes_spec D hd (Nat.clog 2 (2 * B + 1))
  exact ⟨hl, hc, hp, (Nat.le_pow_clog (by decide : 1 < 2) _).trans hm⟩

def reconstruct (D : ℕ) (hd : 0 < D) (B : ℕ) (u : (p : ℕ) → ZMod p) : ℤ :=
  signedCRT (moduli D B) (moduli_spec D B hd).2.1 B u

theorem reconstruct_exact (D : ℕ) (hd : 0 < D) (B : ℕ) (u : (p : ℕ) → ZMod p)
    (z : ℤ) (hb : |z| ≤ B)
    (hu : ∀ p : ℕ, p.Prime → p.Coprime D → u p = (z : ZMod p)) :
    reconstruct D hd B u = z := by
  obtain ⟨_, _, hp, hs⟩ := moduli_spec D B hd
  exact signedCRT_exact _ _ (fun p h => (hp p h).1.ne_zero) _ hs u z hb
    (fun p h => hu p (hp p h).1 (hp p h).2)

end DyadicRank
