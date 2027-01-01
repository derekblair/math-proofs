import MathProofs.DyadicRank.StoredBiasRole
import MathProofs.DyadicRank.Division

/-! Place each row contiguously. Decode the running destination
index by a restoring division, followed by the role subtraction.
If n is zero the index type is empty and no division is performed. -/
namespace DyadicRank.StoredBias
open StoredJet (Site)
open Batch (bits lt_two_pow)
variable {n p : ℕ}

def number (i : Site n p) : Fin ((2+p)*n) :=
  ⟨i.2.val + n*row i.1, by
    calc
      _ < n+n*row i.1 := Nat.add_lt_add_right i.2.isLt _
      _ = (row i.1+1)*n := by ring
      _ ≤ (2+p)*n := Nat.mul_le_mul_right n (row_lt i.1)⟩

def parts (j : Fin ((2+p)*n)) :=
  Bits.divide (bits n) n (bits ((2+p)*n)) j.val

theorem index_pos (j : Fin ((2+p)*n)) : 0 < n := by
  have hj := Nat.zero_lt_of_lt j.isLt
  by_contra h
  rw [show n = 0 by omega,mul_zero] at hj
  omega

theorem parts_spec (j : Fin ((2+p)*n)) :
    parts j = (j.val/n,j.val%n,bits ((2+p)*n)*(bits n+1)) := by
  have hn := index_pos j
  exact Bits.divide_spec _ _ hn (lt_two_pow n).le _ _ (j.isLt.trans (lt_two_pow _))

theorem parts_lt (j : Fin ((2+p)*n)) :
    (parts j).1 < 2+p ∧ (parts j).2.1 < n := by
  have hn := index_pos j
  rw [parts_spec]
  exact ⟨(Nat.div_lt_iff_lt_mul hn).mpr j.isLt,Nat.mod_lt _ hn⟩

def locate (j : Fin ((2+p)*n)) : Site n p × ℕ :=
  let a := parts j
  let u := lane a.1 (parts_lt j).1
  ((u.1,⟨a.2.1,(parts_lt j).2⟩),a.2.2+u.2)

def indexCost (n p : ℕ) := bits ((2+p)*n)*(bits n+1)+bits (2+p)

theorem locate_fee (j : Fin ((2+p)*n)) : (locate j).2 = indexCost n p :=
  congrArg₂ Nat.add (congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) (parts_spec j))
    (congrArg Prod.snd (lower_eq _ (parts_lt j).1))

theorem locate_number (i : Site n p) : (locate (number i)).1 = i := by
  have hn := Nat.zero_lt_of_lt i.2.isLt
  have ha : (number i).val/n = row i.1 ∧ (number i).val%n = i.2.val :=
    (Nat.div_mod_unique hn).mpr ⟨rfl,i.2.isLt⟩
  have hr : (parts (number i)).1 = row i.1 :=
    (congrArg Prod.fst (parts_spec (number i))).trans ha.1
  have hu (x : ℕ) (hx : x < 2+p) (he : x = row i.1) : (lane x hx).1 = i.1 := by
    subst x
    exact congrArg Prod.fst (lane_spec i.1)
  refine Prod.ext (hu _ (parts_lt (number i)).1 hr) (Fin.ext ?_)
  exact (congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) (parts_spec (number i))).trans ha.2

end DyadicRank.StoredBias
