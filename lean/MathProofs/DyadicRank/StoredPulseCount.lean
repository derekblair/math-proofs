import MathProofs.DyadicRank.StoredPulseWrite

/-! Both sides of every right descent appear in the event stream.
A sign needs two gates but no displacement. -/
noncomputable section
namespace DyadicRank.StoredPulse
open StoredJet (Program)
open StoredNumber (Reg)
open StoredOffset (Tree)
open StoredSink (ports labels)
open Tape (Code)
variable {n p u : ℕ} {P : Program n p}

def sums : {P : Program n p} → Tree P → ℕ
  | _, .leaf _ => 0
  | _, .plus l r => sums l + sums r + 1
  | _, .minus l => sums l

theorem sums_le (v : Tree P) : 2*sums v ≤ v.pushes := by
  induction v with
  | leaf _ => exact le_rfl
  | plus l r hl hr =>
    rw [sums,Tree.pushes]
    omega
  | minus l hl =>
    rw [sums,Tree.pushes]
    omega

theorem length_eq (v : Tree P) : (script v).length = P.code.length + 2*sums v := by
  induction v with
  | leaf _ => simp only [script,gates,List.length_map,sums,Nat.mul_zero,Nat.add_zero]
  | plus l r hl hr =>
    simp only [script,List.length_append,hl,hr,gates,List.length_map,List.length_cons,
      List.length_nil,StoredPad.plus,StoredBuild.Block.move,sums]
    omega
  | minus l hl =>
    simp only [script,List.length_append,hl,gates,List.length_map,List.length_cons,
      List.length_nil,StoredPad.minus,StoredBuild.Block.move,sums]
    omega

def columns (w : ℕ) : List (Event n p) → ℕ
  | [] => 0
  | .up::es | .down::es => w + columns w es
  | .gate _ g::es => ports g * (w+1) + columns w es

theorem columns_append (w : ℕ) (es fs : List (Event n p)) :
    columns w (es ++ fs) = columns w es + columns w fs := by
  induction es with
  | nil => exact (Nat.zero_add _).symm
  | cons e es ih =>
    cases e <;> simp only [List.cons_append,columns,ih,Nat.add_assoc]

theorem columns_gates (w : ℕ) (ps : Code (Reg n p u)) :
    columns w (gates ps) = labels ps * (w+1) := by
  induction ps with
  | nil => exact (Nat.zero_mul _).symm
  | cons op ps ih =>
    obtain ⟨i,g⟩ := op
    rw [labels,Nat.add_mul,← ih]
    rfl

end DyadicRank.StoredPulse
