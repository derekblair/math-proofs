import MathProofs.Erdos151.RamseyRank99
import MathProofs.Erdos151.RamseyTwo97
import MathProofs.Erdos151.RamseyPartition96

/-! Convert the tie-sensitive high branches to finite checks on slots.
Use either an unrestricted exclusion or the exact budget of 54. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window96
open ActiveCuts.RowMasks.CutSearch

def offset99 (d c : ℕ) := 67 + 5*d - (c + d*d)

def highStage (d c : ℕ) : Prop :=
  Rank99.Stage (Fin 34) 6 25 68 d c
    (fun x s => s + 5*x ≤ offset99 d c + x*x + (if 5 ≤ x ∧ x ≤ d then 1 else 0))
    (fun g => Positive97.Free99.Excluded g ∨ completions g 7 8 54 = [])

theorem noHigh_of_stages (tests : ∀ p ∈ above76, highStage p.1 p.2) : NoHigh := by
  intro X r v deg cut high p j best
  have cost : ∀ z ∈ above76,
      2*z.2 + 2*(z.1*z.1) + 2*offset99 z.1 z.2 = 10*z.1 + 134 := by decide
  have h := r.thin34.away (mem_univ v)
  obtain ⟨⟨w,i,d,c⟩,rule⟩ := (local_iff h cut (cost p j)).mp best
  have size := dual_size (G := r.graph) (mem_univ v)
  rw [card_univ,Fintype.card_fin,deg] at size
  have n : (dual r.graph univ v).card = 25 := by omega
  obtain ⟨g,empty,f,layout⟩ := Rank99.restore (tests p j) h n cut i d c rule
  rcases empty with no|empty
  · apply no_high_copy r deg cut high
    apply Positive97.of_layout r layout deg
    intro xs j
    obtain ⟨m,pass⟩ := List.mem_filter.mp j
    exact (no xs m pass).elim
  have m : mass r.graph univ = 260 := by
    rw [r.mass_eq]
    exact le_antisymm r.upper r.lower
  obtain ⟨ws,bits,_,_,_,found⟩ := complete r.thin34 (mem_univ v) layout deg (t := 54) (by omega)
  rw [empty] at found
  exact List.not_mem_nil found

end Erdos151.Window96
