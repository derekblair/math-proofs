import MathProofs.Erdos151.RamseyGuard100
import MathProofs.Erdos151.RamseyActiveFloors

/-! A direct mass bound for the contact test using three deletion floors.
There is no separate order-34 floor or count of tight deletions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.CutFloor103

variable {A : SimpleGraph (Fin 34)}

/-- Twice the required number of surviving edges at a prescribed degree. -/
def At (A : SimpleGraph (Fin 34)) (d m : ℕ) : Prop :=
  ∀ x, (neighborsIn A univ x).card = d → m ≤ mass A (dual A univ x)

/-- Restrict a floor on all smaller graphs to a closed-neighborhood deletion. -/
theorem at_degree (h : Thin A univ 8) {d n e : ℕ} (size : n + d = 33)
    (floor : ActiveCuts.Floor (Fin 34) 7 n e) : At A d (2*e) := by
  intro x deg
  have eq := dual_size (G := A) (S := univ) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at eq
  exact floor (h.away (mem_univ x)) (by omega)

/-- The slope-fourteen line needs only 82 edges at a six and the basic
edge bounds at degrees below six. -/
theorem mass260 (h : Thin A univ 8)
    (six : At A 6 164) (seven : At A 7 152) (eight : At A 8 136) :
    260 ≤ mass A univ := by
  have line : ∀ x ∈ (univ : Finset (Fin 34)),
      14 * (neighborsIn A univ x).card + 152 ≤ mass A (dual A univ x) +
        2 * ((neighborsIn A univ x).card * (neighborsIn A univ x).card) := by
    intro x i
    obtain ⟨size,low⟩ := edge_bounds 7 (by decide) (h.away i)
    rw [show cutoff 7 = 30 by decide] at size
    have n := dual_size (G := A) i
    rw [card_univ,Fintype.card_fin] at n
    have := h.deg i
    rcases (show (neighborsIn A univ x).card = 4 ∨ (neighborsIn A univ x).card = 5 ∨
        (neighborsIn A univ x).card = 6 ∨ (neighborsIn A univ x).card = 7 ∨
        (neighborsIn A univ x).card = 8 by omega) with d|d|d|d|d
    · rw [show (dual A univ x).card = 29 by omega, show edgeFloor 7 29 = 97 by decide] at low
      rw [d]
      omega
    · rw [show (dual A univ x).card = 28 by omega, show edgeFloor 7 28 = 86 by decide] at low
      rw [d]
      omega
    · have := six x d
      rw [d]
      omega
    · have := seven x d
      rw [d]
      omega
    have := eight x d
    rw [d]
    omega
  have bound := h.line_bound line
  rw [card_univ,Fintype.card_fin] at bound
  obtain ⟨_,even⟩ := mass_even A univ
  omega

/-- Deletion floors needed only on a residual with no spanning copy. -/
def Inputs : Prop :=
  ∀ {lo hi : ℕ} {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph lo hi X),
    ¬ Contains34 X → At r.graph 6 164 ∧ At r.graph 7 152 ∧ At r.graph 8 134

open ActiveCuts.RowMasks.CutSearch
open Positive97.Guard100

/-- Passing the guarded stages raises the degree-eight floor by one edge. -/
theorem of_stages (floors : Inputs)
    (tests : Rank99.Stages (Fin 34) 6 25 67 6 Window94.outer Settled)
    {lo hi : ℕ} {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph lo hi X)
    (out : ¬ Contains34 X) : 260 ≤ ∑ x, (X x).card := by
  obtain ⟨six,seven,eight⟩ := floors r out
  rw [← r.mass_eq]
  refine mass260 r.thin34 six seven ?_
  intro x d
  have := eight x d
  obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
  by_contra! small
  exact out (Positive97.Guard100.copy tests r x ⟨d,by omega⟩)

end Erdos151.CutFloor103
