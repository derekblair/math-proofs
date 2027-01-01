import MathProofs.Erdos151.RamseyPairSurplus

/-! Conditional lists for both endpoint tests. Membership is necessary
for a passing layer with long rows. It does not exhibit such a layer. -/
open Finset
namespace Erdos151.MarkSums
open Frozen

abbrev Counts := ℕ × ℕ × ℕ

def at131 : List Counts :=
  [(0,24,44),
   (1,23,43), (1,24,42), (1,24,43),
   (2,22,42), (2,23,41), (2,23,42), (2,24,40), (2,24,41), (2,24,42),
   (3,21,41), (3,22,40), (3,22,41), (3,23,39), (3,23,40), (3,23,41),
   (3,24,38), (3,24,39), (3,24,40), (3,24,41),
   (4,20,40), (4,21,39), (4,21,40), (4,22,38), (4,22,39), (4,22,40),
   (4,23,38), (4,23,39), (4,23,40), (4,24,38), (4,24,39), (4,24,40),
   (5,19,39), (5,20,38), (5,20,39), (5,21,38), (5,21,39), (5,22,38),
   (5,22,39), (5,23,39), (5,24,39),
   (6,18,38)]

def at132 : List Counts :=
  [(2,24,40), (3,23,39), (3,24,38), (3,24,39), (4,22,38), (4,23,38), (4,24,38)]

theorem list_sizes : at131.length = 42 ∧ at131.Nodup ∧ at132.length = 7 ∧ at132.Nodup := by
  decide +kernel

/-- Only these scalar restrictions are needed for the two lists. -/
def Fits (m t p s : ℕ) : Prop :=
  m ≤ 238 + t + p ∧ m + s + t ≤ 306 ∧ 68 ≤ s + 2*t + p ∧
    Pass m t p s ∧ ContactPass m t p s ∧ ¬ (m = 262 ∧ s = 38 ∧ ((t = 6 ∧ p = 19) ∨ (t = 5 ∧ p = 23)))

def Complete (m : ℕ) (xs : List Counts) : Prop :=
  ∀ t ≤ 8, ∀ p ≤ 24, ∀ j ≤ 8, Fits m t p (36+j) ↔ (t,p,36+j) ∈ xs

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem complete131 : Complete 262 at131 := by
  unfold Complete Fits Pass ContactPass
  decide +kernel

theorem complete132 : Complete 264 at132 := by
  unfold Complete Fits Pass ContactPass
  decide +kernel

variable {X : Point → Finset Point} {L : Point → Label} {e : ℕ} {xs : List Counts}

set_option synthInstance.maxSize 2048 in
theorem endpoint (p : ActiveCuts.Inputs World) (lo : 131 ≤ e) (table : Complete (2*e) xs)
    (m : (∑ x, (X x).card) = 2*e) (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ xs := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have t : (blank L).card ≤ 8 := by
    have := h.blanks.excludes (ramsey_four _)
    omega
  have lower := sum_le_sum (s := univ) fun a _ => long a
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,Frozen.sum_rows] at lower
  have budget := h.budget
  have privateBound := h.mass_private
  rw [g.mass_eq,m] at budget privateBound
  rw [← Frozen.private_total] at privateBound
  obtain ⟨single,limit⟩ := h.singleton_count
  have a := necessary p ok
  have b := contact_necessary p ok
  rw [m] at a b
  have fits : Fits (2*e) (blank L).card (once L).card (∑ x, (L x).card) := by
    refine ⟨privateBound,budget,single,a,b,?_⟩
    rintro ⟨eq,i,j⟩
    exact Bool.noConfusion (ok.symm.trans (exclude_tight131 p long (m.trans eq) i j))
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le (show 36 ≤ ∑ x, (L x).card by omega)
  have small : j ≤ 8 := by omega
  rw [eq] at fits ⊢
  exact (table _ t _ limit j small).mp fits

def EndpointTest (e : ℕ) (xs : List Counts) : Prop :=
  ∀ X : Point → Finset Point, ResidualGraph e e X → ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ xs →
    layerTest 9 6 30 118 134 X L false = false

theorem EndpointTest.reduce (h : EndpointTest e xs) (p : ActiveCuts.Inputs World)
    (lo : 131 ≤ e) (table : Complete (2*e) xs) : Test e e := by
  intro X r out L inv _
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (h X r out L inv
      (endpoint p lo table (le_antisymm r.upper r.lower) long ok))

end Erdos151.MarkSums

namespace Erdos151
open MarkSums

theorem bound_from_endpoint_lists {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (f : ActiveCuts.Inputs (Fin 34))
    (p : ActiveCuts.Inputs World) (short : OrientedShortFrom 125)
    (sparse : MarkSums.Test 125 130) (first : EndpointTest 131 at131)
    (second : EndpointTest 132 at132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_mark_sums G hk n h f p short sparse
    (first.reduce p (by decide) complete131) (second.reduce p (by decide) complete132)

end Erdos151
