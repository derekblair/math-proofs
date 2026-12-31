import MathProofs.DyadicRank.StoredCoeffMix
import MathProofs.DyadicRank.StoredLayerFlow

/-! Serialize the packets in layout order. The generated stream also
determines the gate count needed to advance to the next table. -/
noncomputable section
namespace DyadicRank.StoredCoeff
open StoredNet (Layout table weight weight_cons flatten)
open StoredLayer (Token tokens stream moves copies)
open Tape (Formula)
variable {I O : Type}

def gates : List (Token I) → ℕ
  | [] => 0
  | .lit _::es | .join _::es => gates es + 1
  | .leaf _::es => gates es + 2
  | .up::es => gates es

theorem gates_append (es fs : List (Token I)) :
    gates (es ++ fs) = gates es + gates fs := by
  induction es with
  | nil => exact (Nat.zero_add _).symm
  | cons e es ih => cases e <;> simp only [List.cons_append,gates,ih] <;> omega

theorem gates_tokens (a : Formula I) : gates (tokens a) = a.size := by
  induction a with
  | lit | leaf => rfl
  | node m a d ha hd =>
    simp only [tokens,gates_append,gates,ha,hd,Formula.size,Nat.add_zero]

theorem gates_stream (xs : List (Formula I)) : gates (stream xs) = weight xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [stream,gates_append,gates_tokens,gates,ih,weight_cons,Nat.add_zero]

def rows (g : O → Packet I) : List O → Packet I
  | [] => ([],0)
  | i::is =>
    let a := g i
    let z := rows g is
    (a.1 ++ [.up] ++ z.1,a.2 + z.2)

theorem rows_spec (g : O → Packet I) (a : O → Formula I) (h : ∀ i, Matches (g i) (a i))
    (l : List O) :
    (rows g l).1 = stream (l.map a) ∧ (rows g l).2 ≤ 6*weight (l.map a) := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    obtain ⟨he,hc⟩ := h i
    constructor
    · simp only [rows,List.map_cons,stream,he,ih.1]
    · simp only [rows,List.map_cons,weight_cons,Nat.mul_add]
      exact Nat.add_le_add hc ih.2

variable [Layout O]

def supply (g : O → Packet I) :=
  rows g (List.ofFn (Layout.number (X := O)).symm)

theorem supply_spec (g : O → Packet I) (a : O → Formula I) (h : ∀ i, Matches (g i) (a i)) :
    (supply g).1 = stream (flatten a) ∧ (supply g).2 ≤ 6*(table a).cost := by
  have hz := rows_spec g a h (List.ofFn (Layout.number (X := O)).symm)
  rw [List.map_ofFn] at hz
  exact hz

end DyadicRank.StoredCoeff
