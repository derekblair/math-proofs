import MathProofs.DyadicRank.StoredWordBuilder
import MathProofs.DyadicRank.StoredNetFamily

/-! Each specialization returns its linked program, the two
relocation charges together, and the arithmetic columns separately. -/
noncomputable section
namespace DyadicRank.StoredWord
open StoredJet (Program Family)
open Route (Input)
open Radix.PrimeTape (Entry)
variable {n b : ℕ}

def generate (o : Order (Fin n)) (N : Input n) (p b : ℕ) :
    Entry → (Program n p × ℕ) × ℕ :=
  if hn : 0 < n then
    let a : Fin n := ⟨0,hn⟩
    let F := build (StoredPad.order o) (StoredPad.hostList N a) p b
    fun q =>
      let z := F q
      (StoredNet.wrap a z.1,z.2)
  else fun _ => ((StoredPad.empty n p,0),0)

theorem generate_eq (o : Order (Fin n)) (N : Input n) (p : ℕ) (q : Entry)
    (hq : q.val ≤ 2^b) :
    (generate o N p b q).1 = StoredNet.generate o N p b q := by
  by_cases h : 0 < n
  · have he := (build_spec (StoredPad.order o) (StoredPad.hostList N ⟨0,h⟩) p q hq).1
    simp only [generate,StoredNet.generate,dite_eq_left h,he]
  · simp only [generate,StoredNet.generate,dite_eq_right h]

def family (o : Order (Fin n)) (N : Input n) (p b : ℕ) : Family n p :=
  let F := generate o N p b
  fun q => (F q).1.1

theorem family_eq (o : Order (Fin n)) (N : Input n) (p b : ℕ) :
    family o N p b = StoredPad.family o N (builder (n+n) p b) := by
  funext q
  by_cases h : 0 < n
  · simp only [family,generate,StoredPad.family,dite_eq_left h,StoredNet.wrap_eq,builder]
  · simp only [family,generate,StoredPad.family,dite_eq_right h]

end DyadicRank.StoredWord
