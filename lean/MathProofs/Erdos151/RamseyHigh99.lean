import MathProofs.Erdos151.RamseyRank99
import MathProofs.Erdos151.RamseyTwo97
import MathProofs.Erdos151.RamseyPartition96

/-! Convert the tie-sensitive high branches to finite checks on slots.
Use either an unrestricted exclusion or the exact budget of 54 or 55. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window96
open ActiveCuts.RowMasks.CutSearch

def offset99 (d c : ℕ) := 67 + 5*d - (c + d*d)

def highStageAt (t d c : ℕ) : Prop :=
  Rank99.Stage (Fin 34) 6 25 68 d c
    (fun x s => s + 5*x ≤ offset99 d c + x*x + (if 5 ≤ x ∧ x ≤ d then 1 else 0))
    (fun g => Positive97.Free99.Excluded g ∨ completions g 7 8 t = [])

abbrev highStage := highStageAt 54

theorem high_copy_of_stages {t : ℕ} (tests : ∀ p ∈ above76, highStageAt t p.1 p.2)
    {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph (76+t) (76+t) X) (v : Fin 34)
    (deg : (neighborsIn r.graph univ v).card = 8)
    (cut : mass r.graph (dual r.graph univ v) = 136)
    (p : ℕ × ℕ) (j : p ∈ above76) (best : Priority r.graph (dual r.graph univ v) p.1 p.2) :
    Contains34 X := by
  have cost : ∀ z ∈ above76,
      2*z.2 + 2*(z.1*z.1) + 2*offset99 z.1 z.2 = 10*z.1 + 134 := by decide
  have h := r.thin34.away (mem_univ v)
  obtain ⟨⟨w,i,d,c⟩,rule⟩ := (local_iff h cut (cost p j)).mp best
  have size := dual_size (G := r.graph) (mem_univ v)
  rw [card_univ,Fintype.card_fin,deg] at size
  have n : (dual r.graph univ v).card = 25 := by omega
  obtain ⟨g,empty,f,layout⟩ := Rank99.restore (tests p j) h n cut i d c rule
  rcases empty with no|empty
  · apply Positive97.of_layout r layout deg
    intro xs j
    obtain ⟨m,pass⟩ := List.mem_filter.mp j
    exact (no xs m pass).elim
  have m : mass r.graph univ = 2*(76+t) := by
    rw [r.mass_eq]
    exact le_antisymm r.upper r.lower
  obtain ⟨ws,bits,_,_,_,found⟩ := complete r.thin34 (mem_univ v) layout deg (t := t) (by omega)
  rw [empty] at found
  exact (List.not_mem_nil found).elim

theorem noHigh_of_stages (tests : ∀ p ∈ above76, highStage p.1 p.2) : NoHigh := by
  intro X r v deg cut high p j best
  exact no_high_copy r deg cut high
    (high_copy_of_stages (t := 54) tests r v deg cut p j best)

end Erdos151.Window96
