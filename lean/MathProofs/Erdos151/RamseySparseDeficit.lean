import MathProofs.Erdos151.RamseyDeletionCost
import MathProofs.Erdos151.RamseyPrivate39
import MathProofs.Erdos151.RamseySparseSeven

/-! Apply both deletion bounds and the additional private group
restrictions to the long-row alternative at 126–130 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

def deficitPass (m t p s : ℕ) : Prop :=
  sevenPass t p s ∧ QuadPass m t p s ∧ DeletionPass m t p s ∧ (t = 5 → p ≤ 23) ∧
    (s = 39 → (t = 5 → p ≤ 22) ∧ (t = 6 → p ≤ 19))

def SparseAfterDeficit : Prop := SparseWithMass deficitPass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterDeficit.reduce (test : SparseAfterDeficit) : SparseAfterSeven := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    have h := of_layer r ok
    have packed := quad_pass h (by rw [r.mass_eq]; have := r.upper; omega)
    have cost := deletion_pass h
    rw [r.mass_eq] at packed cost
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,packed,cost,five_private long ok,private39 long ok⟩)

end MarkSums
open MarkSums

theorem bound_from_sparse_deficit {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (short : OrientedShortFrom 126)
    (sparse : SparseAfterDeficit) (first : EndpointTest 131 pairLoad131)
    (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_sparse_seven G hk n h short (SparseAfterDeficit.reduce sparse) first second

end Erdos151
