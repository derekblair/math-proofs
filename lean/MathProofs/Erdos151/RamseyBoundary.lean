import MathProofs.Erdos151.RamseyFivePairs
import MathProofs.Erdos151.RamseySixRows
import MathProofs.Erdos151.RamseySevenCost
import MathProofs.Erdos151.RamseyOriented
import MathProofs.Erdos151.RamseySecondCut

/-! The remaining tests after orienting the short edge and charging
contacts to pairs of private groups. No coverage premise is needed
for the implications proved here. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

def BoundaryInventory (L : Fin 34 → Finset (Fin 6)) (m : ℕ) : Prop :=
  ContactInventory L m ∧
  ((blank L).card = 5 → (once L).card = 23 →
    (twice L).card ≤ 3 ∧ 38 ≤ (∑ x, (L x).card) ∧ m ≤ 262) ∧
  ((blank L).card = 6 → (once L).card = 21 →
    37 ≤ (∑ x, (L x).card) ∧ m ≤ 262) ∧
  ((blank L).card = 7 → (once L).card = 20 → (twice L).card ≤ 2 ∧ m ≤ 260)

theorem Frozen.boundary (ok : layerTest 9 6 30 118 134 X L false = true)
    (inv : ContactInventory L (∑ i, (X i).card)) : BoundaryInventory L (∑ i, (X i).card) := by
  have r := residual_of_layer ok
  have h := of_layer r ok
  have c := covers_blanks ok
  have bd := h.budget
  rw [r.mass_eq] at bd
  obtain ⟨_,even⟩ := mass_even r.graph univ
  rw [r.mass_eq] at even
  refine ⟨inv,?_,?_,?_⟩
  · intro five p
    obtain ⟨w,f⟩ := h.short_group p
    have q := (FiveBudget.mk h c five f).pairs
    have := double_count L
    exact ⟨q,by omega,by omega⟩
  · intro six p
    have t := (SixBudget.mk h c six p).min_rows (fun i => (inv.1.1.1 i).1)
    exact ⟨t,by omega⟩
  · intro seven p
    rw [← r.mass_eq]
    exact h.seven_hits c seven p

def BoundaryTest34 (lo hi : ℕ) : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ∀ r : ResidualGraph lo hi X, ¬ Contains34 X →
    ((∑ i, (X i).card) = 238 → (∀ x, (X x).card = 7) ∧
      ∀ v, Sharp26 r.graph (dual r.graph univ v)) →
    ∀ L : Fin 34 → Finset (Fin 6), BoundaryInventory L (∑ i, (X i).card) →
      layerTest 9 6 30 118 134 X L false = false

theorem BoundaryTest34.contact {lo hi} (h : BoundaryTest34 lo hi) : ContactTest34 lo hi := by
  intro X r out reg L inv
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have sharp (m : (∑ i, (X i).card) = 238) (v : Fin 34) :=
      r.thin34.second119 (by simp) (r.mass_eq.trans m) v (mem_univ v)
    exact ok.symm.trans (h X r out (fun m => ⟨reg m,sharp m⟩) L (boundary ok inv))

structure BoundaryTests34 : Prop where
  short : OrientedShort34
  sparse : BoundaryTest34 119 130
  first : BoundaryTest34 131 131
  second : BoundaryTest34 132 132

theorem BoundaryTests34.contacts (h : BoundaryTests34) : ContactTests34 :=
  ⟨h.short.short,h.sparse.contact,h.first.contact,h.second.contact⟩

theorem bound_from_boundary {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : BoundaryTests34) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_contacts G hk n h t.contacts

end Erdos151
