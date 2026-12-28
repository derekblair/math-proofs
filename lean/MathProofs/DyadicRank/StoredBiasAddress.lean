import MathProofs.DyadicRank.StoredBiasIndex

/-! The measured inverse covers the entire interval. In the other
direction, compute the address for a requested site by a role adder,
a rectangular word product and a vertex adder. -/
namespace DyadicRank.StoredBias
open StoredJet (Site)
open Sieve.Pinned (Role)
open Batch (bits lt_two_pow)
variable {n p : ℕ}

theorem row_lane (x : ℕ) (hx : x < 2+p) : row (lane x hx).1 = x := by
  have ha : ∃ i : Role p, row i = x := by
    by_cases h : x < 2
    · rcases (show x = 0 ∨ x = 1 by omega) with h0 | h1
      · exact ⟨.inl false,h0.symm⟩
      · exact ⟨.inl true,h1.symm⟩
    · exact ⟨.inr ⟨x-2,by omega⟩,by simp only [row]; omega⟩
  obtain ⟨i,rfl⟩ := ha
  rw [lane_spec]

theorem number_locate (j : Fin ((2+p)*n)) : number (locate j).1 = j := by
  apply Fin.ext
  change (parts j).2.1 + n*row (lane _ (parts_lt j).1).1 = j.val
  rw [row_lane,parts_spec]
  exact Nat.mod_add_div _ _

def order (n p : ℕ) : Site n p ≃ Fin ((2+p)*n) :=
  ⟨number,fun j => (locate j).1,locate_number,number_locate⟩

def label (i : Role p) :=
  let l := bits (2+p)
  match i with
  | .inl b => Bits.adc l 0 (if b then 1 else 0) 0
  | .inr j => Bits.adc l 2 j.val 0

theorem label_eq (i : Role p) : label i = (row i,bits (2+p)) := by
  have hl := lt_two_pow (2+p)
  cases i with
  | inl b =>
    have he (x : ℕ) (hx : x ≤ 1) := Bits.adc_spec (bits (2+p)) 0 x 0
      (by omega) (by omega) (by decide)
    cases b <;> simp [label,row,he 0 (by decide),he 1 (by decide)]
  | inr j =>
    simpa only [label,row,Nat.add_zero] using
      Bits.adc_spec (bits (2+p)) 2 j.val 0 (by omega) (by omega) (by decide)

def flatten (i : Site n p) :=
  let w := bits ((2+p)*n)
  let l := label i.1
  let t := Wide.multiply w n (bits (2+p)) l.1
  let u := Bits.adc w i.2.val t.1 0
  (u.1,l.2+t.2+u.2)

def addressCost (n p : ℕ) := bits (2+p)+2*bits ((2+p)*n)*bits (2+p)+bits ((2+p)*n)

theorem flatten_eq (i : Site n p) : flatten i = ((number i).val,addressCost n p) := by
  have h : i.2.val+n*row i.1 < 2^bits ((2+p)*n) := (number i).isLt.trans (lt_two_pow _)
  have hn : n < 2^bits ((2+p)*n) :=
    (Nat.le_mul_of_pos_left n (show 0 < 2+p by omega)).trans_lt (lt_two_pow _)
  have ht := Wide.multiply_spec (bits ((2+p)*n)) n (bits (2+p)) (row i.1) hn
    ((row_lt i.1).trans (lt_two_pow _)) (by omega)
  have hu := Bits.adc_spec (bits ((2+p)*n)) i.2.val (n*row i.1) 0 (by omega) (by omega) (by decide)
  simp only [flatten,label_eq,ht,hu,Nat.add_zero,addressCost,number]

end DyadicRank.StoredBias
