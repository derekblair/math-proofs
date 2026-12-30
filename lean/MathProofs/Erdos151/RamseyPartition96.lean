import MathProofs.Erdos151.RamseyPriority96
import MathProofs.Erdos151.RamseyNoHigh96

/-! On the four outstanding branches the copy test is equivalent to
exclusion. Together with the other eight branches this covers every
degree-eight deletion leaving 68 edges at order 34 and size 130. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window96
open Reference

def CopyHigh : Prop :=
  ∀ {X : Index → Finset Index} (r : ResidualGraph 130 130 X) (x : Index),
    (neighborsIn r.graph univ x).card = 8 → mass r.graph (dual r.graph univ x) = 136 →
    High r.graph (dual r.graph univ x) →
    ∀ p ∈ above76, Priority r.graph (dual r.graph univ x) p.1 p.2 → Contains34 X

def NoHigh : Prop :=
  ∀ {X : Index → Finset Index} (r : ResidualGraph 130 130 X) (x : Index),
    (neighborsIn r.graph univ x).card = 8 → mass r.graph (dual r.graph univ x) = 136 →
    High r.graph (dual r.graph univ x) →
    ∀ p ∈ above76, Priority r.graph (dual r.graph univ x) p.1 p.2 → False

theorem copy_iff_absent : CopyHigh ↔ NoHigh := by
  constructor
  · intro copy X r x deg cut high p i best
    exact no_high_copy r deg cut high (copy r x deg cut high p i best)
  intro absent X r x deg cut high p i best
  exact (absent r x deg cut high p i best).elim

theorem cover_cut (last : NoHigh) {X : Index → Finset Index}
    (r : ResidualGraph 130 130 X) (x : Index)
    (deg : (neighborsIn r.graph univ x).card = 8)
    (cut : mass r.graph (dual r.graph univ x) = 136)
    (first : Window94.Minimum r.graph (dual r.graph univ x) 10 through76 → Contains34 X) :
    Contains34 X := by
  have size := dual_size (G := r.graph) (mem_univ x)
  rw [card_univ,Fintype.card_fin,deg] at size
  have n : (dual r.graph univ x).card = 25 := by omega
  by_cases test : Window94.Minimum r.graph (dual r.graph univ x) 10 through76
  · exact first test
  obtain ⟨high,p,k,best⟩ := priority (r.thin34.away (mem_univ x)) n cut test
  exact (last r x deg cut high p k best).elim

end Erdos151.Window96
