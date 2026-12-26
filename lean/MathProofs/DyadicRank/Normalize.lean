import MathProofs.DyadicRank.Division
import MathProofs.DyadicRank.EdgeCopies

/-! Finish the unit-weight sieve with a bounded binary division.
The remainder vanishes, also when no copies exist. -/
noncomputable section
namespace DyadicRank.Sieve
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V]

def numerator (o : Order V) (N : V → List V) (R p : ℕ) :=
  (labeled o N R 1 (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1)).natAbs

theorem numerator_le (o : Order V) (N : V → List V) (hn : ∀ x, x ∉ N x) (R p : ℕ) :
    numerator o N R p ≤ (Fintype.card V)^(2+p) := by
  have h : small 1 (fun _ : V => 1) := by intro x; simp
  unfold numerator
  rw [literal _ _ hn _ _ _ _ _ le_rfl h h (fun _ => h)]
  apply Int.ofNat_le.mp
  rw [← Int.abs_eq_natAbs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : V, ∑ _y : V, ∑ _f : Fin p → V, (1:ℤ) := by
      refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro y _
      split
      · rw [one_mul, one_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
        intro f _
        split <;> simp
      · simp
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_mul, pow_add]
      ring

theorem numerator_eq (o : Order V) (N : V → List V) (hn : ∀ x, x ∉ N x)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (R p : ℕ) :
    numerator o N R p = 2*p.factorial * copies (fun x => (N x).toFinset) p := by
  have h : small 1 (fun _ : V => 1) := by intro x; simp
  have he := labeled_eq o N R 1 _ _ (fun _ : Fin p => fun _ => 1) le_rfl h h (fun _ => h)
  rw [Hier.inject_eq] at he
  simp only [lift_one] at he
  rw [biclique_copies _ _ (by simpa using hn) (by simpa using hs)] at he
  have hh : labeled o N R 1 (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1) =
      ((2*p.factorial * copies (fun x => (N x).toFinset) p : ℕ) : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [he]
    push_cast
    rfl
  rw [numerator, hh, Int.natAbs_natCast]

def inputBits (n p : ℕ) := 1 + Nat.clog 2 n * (2+p)

def finish (o : Order V) (N : V → List V) (R p : ℕ) :=
  Bits.divide (Nat.clog 2 (2*p.factorial)) (2*p.factorial)
    (inputBits (Fintype.card V) p) (numerator o N R p)

theorem finish_spec (o : Order V) (N : V → List V) (hn : ∀ x, x ∉ N x)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (R p : ℕ) (hp : 3 ≤ p) :
    finish o N R p = ((edgeSets (fun x => (N x).toFinset) p).card, 0,
      inputBits (Fintype.card V) p * (Nat.clog 2 (2*p.factorial)+1)) := by
  have hd := Nat.mul_pos (by decide : 0 < 2) (Nat.factorial_pos p)
  have he : numerator o N R p < 2^inputBits (Fintype.card V) p := by
    have ha := (numerator_le o N hn R p).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)
    rw [inputBits, pow_add, pow_one, pow_mul]
    have hh : 0 < (2^Nat.clog 2 (Fintype.card V))^(2+p) := by positivity
    omega
  rw [finish, Bits.divide_spec _ _ hd (Nat.le_pow_clog (by decide) _) _ _ he,
    ← normalized_edges o N hn hs R p hp]
  have hz : numerator o N R p % (2*p.factorial) = 0 := by
    rw [numerator_eq o N hn hs, Nat.mul_mod_right]
  rw [hz]
  rfl

end DyadicRank.Sieve
