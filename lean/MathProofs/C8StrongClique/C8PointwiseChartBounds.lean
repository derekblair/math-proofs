import MathProofs.C8StrongClique.C8GenericPorts
open scoped BigOperators

namespace C8Skeleton.Pointwise
open Finset
open Ports

structure Data (k : Nat) where
  g : Graph
  weights : Nat
  base : Nat
  paths : List (ContactPath k)

def Valid {k : ℕ} (d : Data k) : Prop :=
  d.g.length = 2*k ∧ OutsideZero (k := k) d.g ∧ PortHull d.g d.weights d.paths ∧
  7 ≤ d.base ∧ (d.base = 7 ∨ ∃ i : Fin (2*k), rowCount d.g i = d.base) ∧
  (∀ i : Fin (2*k), rowCount d.g i ≤ d.base) ∧
  (∑ i : Fin (2*k), weightAt d.weights i) ≤ 7 ∧
  ((insideCand (k := k) d.g).card +
    (∑ i : Fin (2*k), weightAt d.weights i * (d.base - rowCount d.g i)) + 21 ≤ 7*d.base) ∧
  ((∀ i : Fin (2*k), rowCount d.g i ≤ 6) →
    (insideCand (k := k) d.g).card +
      (∑ i : Fin (2*k), weightAt d.weights i * (6-rowCount d.g i)) ≤ 23)

instance {k : ℕ} (d : Data k) : Decidable (Valid d) := by
  unfold Valid
  infer_instance

theorem rowCount_le_degree {k : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Fin (2*k) ↪ V) {g : Graph}
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (i : Fin (2*k)) :
    rowCount g i ≤ G.degree (c i) := by
  classical
  rw [← rowCount_chart c amb i, ← card_map c]
  apply card_le_card
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp ha).2

theorem bounds {k : ℕ} {V : Type*} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (d : Data k) (valid : Valid d)
    (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj d.g i.val j.val = true ↔ G.Adj (c i) (c j))
    (pair : ∀ i : Fin k, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (support : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (Δ : ℕ) (cap : ∀ v, G.degree v ≤ Δ) :
    (7 ≤ Δ → H.edgeFinset.card ≤ 7*Δ - 21) ∧
    (Δ = 6 → H.edgeFinset.card ≤ 23) := by
  classical
  obtain ⟨sz,zero,ports,lo,base_at,rows,sumw,start,start6⟩ := valid
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  have inc := interior_le_insideCand c amb pair strong sub
  have port (u : C8ActualIncidence.Exterior c) (i : Fin (2*k)) (a : H.Adj (c i) u.val) :
      d.weights.testBit i.val = true :=
    port_must_be_weighted d.weights d.paths ports zero sz c u.val
      (fun j e => u.property ⟨j,e.symm⟩) amb pair sub strong free i a
  have col (u : C8ActualIncidence.Exterior c) :=
    column_of_allowed_ports c d.weights u.val sub (port u)
  have rc (i : Fin (2*k)) := rowCount_chart c amb i
  have caps (i : Fin (2*k)) := cap (c i)
  have capRow (i : Fin (2*k)) : rowCount d.g i ≤ Δ :=
    (rowCount_le_degree G c amb i).trans (caps i)
  constructor
  · intro d7
    have hBase : d.base ≤ Δ := by
      rcases base_at with h | ⟨j,h⟩
      · omega
      · rw [← h]
        exact capRow j
    apply C8ActualIncidence.edge_bound_of_base G H c (weightAt d.weights)
      (base := d.base) (core := (insideCand (k := k) d.g).card)
      caps support inc col (fun i => by rw [rc]; exact rows i) hBase sumw
    simpa only [rc] using start
  · intro d6
    have rr (i : Fin (2*k)) :
        (univ.filter fun u : C8ActualIncidence.Exterior c => G.Adj (c i) u.val).card
          ≤ 6 - rowCount d.g i := by
      have cap6 : G.degree (c i) ≤ 6 := by simpa only [d6] using caps i
      simpa only [rc] using C8ActualIncidence.row_bound G c i 6 cap6
    have outside := C8WeightedIncidence.weighted_incidence
      (fun i (u : C8ActualIncidence.Exterior c) => G.Adj (c i) u.val)
      (fun i (u : C8ActualIncidence.Exterior c) => H.Adj (c i) u.val)
      (weightAt d.weights) (rowCount d.g) 6 col rr
    have b := C8ActualIncidence.total_le H c support
    have h := start6 (fun i => by simpa only [d6] using capRow i)
    omega

end C8Skeleton.Pointwise
