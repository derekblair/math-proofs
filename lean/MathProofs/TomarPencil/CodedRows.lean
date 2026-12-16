import MathProofs.TomarPencil.Cube
import MathProofs.TomarPencil.Stripes

/-! Check inclusion of the entire cube of admissible rows in the digits
of the data used by the projection search. Malformed rows contribute no bit. -/
namespace TomarPencil
open Bands ExactCover

namespace ExactCover.Tape
variable (D : Tape)

def tupleBit (j : ℕ) :=
  let a := D.digit j 0
  let b := D.digit j 1
  let c := D.digit j 2
  let d := D.digit j 3
  let e := D.digit j 4
  let f := D.digit j 5
  if a < 9 ∧ b < 9 ∧ c < 9 ∧ d < 9 ∧ e < 9 ∧ f < 9 then
    1 <<< index a b c d e f
  else 0

def vector : ℕ → ℕ
  | 0 => 0
  | n+1 => D.tupleBit n ||| vector n

def Reads (j : ℕ) (s : Six) : Prop :=
  D.digit j 0 = s.x.val ∧ D.digit j 1 = s.y.val ∧ D.digit j 2 = s.z.val ∧
  D.digit j 3 = s.u.val ∧ D.digit j 4 = s.v.val ∧ D.digit j 5 = s.w.val

theorem read_one {j : ℕ} {s : Six} (h : (D.tupleBit j).testBit s.code = true) : D.Reads j s := by
  unfold tupleBit at h
  dsimp only at h
  split at h
  · rename_i k
    obtain ⟨a,b,c,d,e,f⟩ := k
    have r := digits a b c d e f
    have t := digits s.x.isLt s.y.isLt s.z.isLt s.u.isLt s.v.isLt s.w.isLt
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
    dsimp only at r t
    rw [h] at r
    unfold Six.code at r
    exact ⟨r.2.1.symm.trans t.2.1,r.2.2.1.symm.trans t.2.2.1,r.2.2.2.1.symm.trans t.2.2.2.1,
      r.2.2.2.2.1.symm.trans t.2.2.2.2.1,r.2.2.2.2.2.1.symm.trans t.2.2.2.2.2.1,
      r.2.2.2.2.2.2.symm.trans t.2.2.2.2.2.2⟩
  simp at h

theorem read_vector {n : ℕ} {s : Six} (h : (D.vector n).testBit s.code = true) :
    ∃ j < n, D.Reads j s := by
  induction n with
  | zero => simp [vector] at h
  | succ n ih =>
    rw [vector,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨n,Nat.lt_succ_self _,D.read_one h⟩
    obtain ⟨j,k,r⟩ := ih h
    exact ⟨j,Nat.lt_succ_of_lt k,r⟩

end ExactCover.Tape

namespace Chart
variable (G : Chart) (D : Tape) (i : Fin 4)

def accounts := G.cube i &&& D.vector D.width == G.cube i

theorem lookup (h : G.accounts D i = true) (s : Six) (hit : ∀ z, G.Hits i s z)
    (safe : Avoids i s) : ∃ j < D.width, D.Reads j s := by
  have b := G.cube_bit i s hit safe
  rw [accounts,beq_iff_eq] at h
  rw [← h,Nat.testBit_and,Bool.and_eq_true] at b
  exact D.read_vector b.2

def allRows : List Tape → List (Fin 4) → Bool
  | [], [] => true
  | d::ds, i::is => decide (i ∉ is) && G.accounts d i && allRows ds is
  | _, _ => false

end Chart
end TomarPencil
