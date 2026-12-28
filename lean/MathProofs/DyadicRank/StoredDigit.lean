import MathProofs.DyadicRank.StoredDagKeys
import MathProofs.DyadicRank.PairAlphabet

/-! Encode a residue with zero and one. Multiplication by the sum
of two units keeps a single copy of the prefix even in the tree.
An odd digit reuses the unit already present in the multiplier. -/
noncomputable section
namespace DyadicRank.StoredDigit
open Finset Tape
open Tape.Ram (SimpleFormula)
open StoredDag (keys)
open scoped Classical
variable {I K : Type}

def twice (a : Formula I) : Formula I :=
  .node true (.node false (.lit 1) (.lit 1)) a

def numeral : ℕ → ℕ → Formula I
  | 0, _ => .lit 0
  | b+1, z =>
    let t := twice (numeral b (z/2))
    if z%2 = 0 then t else .node false t (.lit 1)

theorem numeral_eq [CommRing K] {b z : ℕ} (x : I → K) (hz : z < 2^b) :
    Formula.value x (numeral b z) = (z : K) := by
  induction b generalizing z with
  | zero =>
    rw [pow_zero] at hz
    simp [numeral,Formula.value,show z = 0 by omega]
  | succ b ih =>
    rw [pow_succ] at hz
    have hd := ih (z := z/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < (2:ℕ))).mpr hz)
    by_cases he : z%2 = 0
    · have h : 2 * (z/2) = z := by omega
      simpa [numeral,twice,Formula.value,he,hd,one_add_one_eq_two] using
        congrArg (fun u : ℕ => (u : K)) h
    · have h : 2 * (z/2) + 1 = z := by omega
      simpa [numeral,twice,Formula.value,he,hd,one_add_one_eq_two] using
        congrArg (fun u : ℕ => (u : K)) h

theorem simple (b z : ℕ) : SimpleFormula (numeral (I := I) b z) := by
  induction b generalizing z with
  | zero => exact Or.inl rfl
  | succ b ih =>
    have hu : SimpleFormula (Formula.lit (I := I) 1) := Or.inr (Or.inl rfl)
    have ht : SimpleFormula (twice (numeral (I := I) b (z/2))) := ⟨⟨hu,hu⟩,ih _⟩
    simp only [numeral]
    split
    · exact ht
    · exact ⟨ht,hu⟩

theorem twice_bound (a : Formula I) : (keys (twice a)).card ≤ (keys a).card+3 := by
  have hu : (keys (Formula.node false (.lit 1) (.lit 1) : Formula I)).card ≤ 2 := by
    rw [keys]
    exact (card_insert_le _ _).trans (by simp [keys])
  rw [twice,keys]
  refine (card_insert_le _ _).trans ?_
  exact (Nat.succ_le_succ (card_union_le _ _)).trans (by omega)

theorem bound (b z : ℕ) : (keys (numeral (I := I) b z)).card ≤ 4*b+1 := by
  induction b generalizing z with
  | zero => simp [numeral,keys]
  | succ b ih =>
    let t := twice (numeral (I := I) b (z/2))
    have ht : (keys t).card ≤ 4*b+1+3 :=
      (twice_bound _).trans (Nat.add_le_add_right (ih _) 3)
    have hu : keys t ∪ keys (.lit 1) = keys t := by
      ext j
      simp only [t,twice,keys,mem_union,mem_insert,mem_singleton]
      tauto
    simp only [numeral]
    split
    · exact ht.trans (by omega)
    · rw [keys,hu]
      exact (card_insert_le _ _).trans (by change (keys t).card + 1 ≤ _; omega)

end DyadicRank.StoredDigit
