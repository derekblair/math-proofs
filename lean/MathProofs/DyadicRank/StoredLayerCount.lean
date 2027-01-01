import MathProofs.DyadicRank.StoredLayerRows

/-! Count visits, cursor steps and copy requests in the very token
stream consumed by the layer. A repeated request is charged again.
Every row includes its final step. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (weight weight_cons)
open Tape (Formula)
open Tape.Formula (size)
variable {I : Type}

def moves : List (Token I) → ℕ
  | [] => 0
  | .lit _::es | .leaf _::es => moves es
  | .up::es | .join _::es => moves es + 1

def copies : List (Token I) → ℕ
  | [] => 0
  | .leaf _::es => copies es + 1
  | .lit _::es | .up::es | .join _::es => copies es

theorem moves_append (es fs : List (Token I)) :
    moves (es ++ fs) = moves es + moves fs := by
  induction es with
  | nil => exact (Nat.zero_add _).symm
  | cons e es ih =>
    cases e <;> simp only [List.cons_append,moves,ih] <;> omega

theorem copies_append (es fs : List (Token I)) :
    copies (es ++ fs) = copies es + copies fs := by
  induction es with
  | nil => exact (Nat.zero_add _).symm
  | cons e es ih =>
    cases e <;> simp only [List.cons_append,copies,ih]
    omega

theorem counts (a : Formula I) :
    (tokens a).length+1 ≤ 2*a.size ∧ moves (tokens a)+1 ≤ a.size ∧
      2*copies (tokens a) ≤ a.size := by
  induction a with
  | lit z => exact ⟨le_rfl,le_rfl,Nat.zero_le _⟩
  | leaf i => exact ⟨(by decide : 2 ≤ 4),(by decide : 1 ≤ 2),le_rfl⟩
  | node m a b ha hb =>
    simp only [tokens,List.length_append,List.length_cons,List.length_nil,
      moves_append,copies_append,moves,copies,size]
    omega

theorem stream_counts (xs : List (Formula I)) :
    (stream xs).length ≤ 2*weight xs ∧ moves (stream xs) ≤ weight xs ∧
      2*copies (stream xs) ≤ weight xs := by
  induction xs with
  | nil => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | cons a xs ih =>
    have := counts a
    simp only [stream,List.length_append,List.length_cons,List.length_nil,
      moves_append,copies_append,moves,copies,weight_cons]
    omega

end DyadicRank.StoredLayer
