import MathProofs.DyadicRank.StoredCoeffRead
import MathProofs.DyadicRank.StoredLayerCount

/-! Generate the token trace without making formula trees. The prefix
per digit is fixed. The suffixes depend on the bits of a single word,
read from high to low. Charge reductions against the unavoidable
doubling gates, even when every digit vanishes. -/
noncomputable section
namespace DyadicRank.StoredCoeff
open StoredLayer (Token tokens)
open StoredDigit (numeral twice)
open Tape (Formula)
open Tape.Formula (size collect)
variable {I A : Type} {q b k : ℕ}

abbrev Packet (I : Type) := List (Token I) × ℕ

def digits : ℕ → ℕ → List (Token I)
  | 0, _ => [.lit 0]
  | b+1, z =>
    [.lit 1,.up,.lit 1,.join false,.up] ++ digits b (z/2) ++
      (if z%2 = 0 then [.join true] else [.join true,.up,.lit 1,.join false])

theorem digits_spec (I : Type) (b z : ℕ) :
    digits (I := I) b z = tokens (numeral b z) ∧
      4*b+1 ≤ (numeral (I := I) b z).size := by
  induction b generalizing z with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ b ih =>
    obtain ⟨he,hl⟩ := ih (z/2)
    by_cases hz : z%2 = 0 <;>
      simp only [digits,numeral,hz,ite_true,ite_false,twice,tokens,size,he,
        List.append_assoc,List.cons_append,List.nil_append,true_and] <;> omega

def terms (b : ℕ) (w : A → ℕ × ℕ) (f : A → I) : List A → Packet I
  | [] => ([.lit 0],0)
  | a::l =>
    let t := terms b w f l
    let h := w a
    (t.1 ++ [.up] ++ digits b h.1 ++ [.up,.leaf (f a),.join true,.join false],t.2+h.2)

def Matches (s : Packet I) (a : Formula I) : Prop :=
  s.1 = tokens a ∧ s.2 ≤ 6*a.size

theorem terms_spec (w : A → ℕ × ℕ) (c : A → ZMod q) (f : A → I)
    (hw : ∀ a, (w a).1 = (c a).val ∧ (w a).2 ≤ 24*(b+1)) (l : List A) :
    Matches (terms b w f l)
      (collect (fun a => .node true (numeral b (c a).val) (.leaf (f a))) l) := by
  induction l with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons a l ih =>
    obtain ⟨hs,hc⟩ := ih
    obtain ⟨hv,hp⟩ := hw a
    obtain ⟨he,hl⟩ := digits_spec I b (c a).val
    constructor
    · simp only [terms,hs,hv,he,collect,tokens,List.append_assoc,List.cons_append,List.nil_append]
    · simp only [terms,collect,size]
      omega

def row (b : ℕ) (e : A ≃ Fin k) (w : A → ℕ × ℕ) (f : A → I) : Packet I :=
  terms b (fun i => w (e.symm i)) (fun i => f (e.symm i)) (List.finRange k)

theorem row_spec (e : A ≃ Fin k) (w : A → ℕ × ℕ) (c : A → ZMod q) (f : A → I)
    (hw : ∀ a, (w a).1 = (c a).val ∧ (w a).2 ≤ 24*(b+1)) :
    Matches (row b e w f) (StoredNet.mixture b e c f) :=
  terms_spec (fun i => w (e.symm i)) (fun i => c (e.symm i)) (fun i => f (e.symm i))
    (fun i => hw (e.symm i)) (List.finRange k)

end DyadicRank.StoredCoeff
