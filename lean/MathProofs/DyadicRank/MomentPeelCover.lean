import MathProofs.DyadicRank.MomentShelterMass
import MathProofs.DyadicRank.MomentLocalBand

/-! An adaptive cover of the residual order. A tile pays its own
trace bound, which can come from either rank or the actual rows.
A blank split allows completely different tiles in the children. -/
noncomputable section
namespace DyadicRank.MomentPeel
open MomentLocal (letters letters_pos mass mass_blank)
open MomentTrace (degree)
open MomentShelter (Active of_rank letters_le mass_le)
open Route (Input)
variable {n : ℕ}

def tile (k z h q : ℕ) := 2^h * (z*q+1)^degree k

inductive Cover (N : Input n) (k z : ℕ) : ℕ → List (Fin n) → ℕ → Prop
  | panel {h vs q} : Active N q h vs → Cover N k z h vs (tile k z h q)
  | fork {h vs a b} : letters N vs = 1 → Cover N k z h (left vs) a →
      Cover N k z h (right vs) b → Cover N k z (h+1) vs (a+b)

variable {k z d h a : ℕ} {N G : Input n} {vs : List (Fin n)}

theorem ranked (k z : ℕ) (hd : bounded (Sparse.host N) d h vs) :
    Cover N k z h vs (tile k z h (2^d-1)) := .panel (of_rank hd)

theorem blank (k z : ℕ) (hd : bounded (Sparse.host N) 0 h vs) :
    Cover N k z h vs (2^h) := by
  simpa [tile] using ranked k z hd

theorem junction (hd : bounded (Sparse.host N) 0 1 vs) : letters N vs = 1 := by
  exact le_antisymm (letters_le (d := 0) (of_rank hd)) (letters_pos N vs)

theorem covered (hc : Cover N k z h vs a)
    (ht : ∀ u q, letters N u ≤ 2*q+1 → letters G u ≤ z*q+1) :
    mass G h vs k ≤ a := by
  induction hc with
  | @panel h vs q ha => exact mass_le (G := G) (b := z*q) ha (fun u => ht u q) k
  | @fork h vs a b he _ _ hl hr =>
    have hb : letters G vs = 1 := le_antisymm
      (by simpa using ht vs 0 (by simp [he])) (letters_pos G vs)
    rw [mass_blank hb]
    exact Nat.add_le_add hl hr

end DyadicRank.MomentPeel
