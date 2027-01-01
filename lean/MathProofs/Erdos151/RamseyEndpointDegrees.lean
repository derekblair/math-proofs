import MathProofs.Erdos151.RamseyQuadReachLimits

/-! At either endpoint the sum of the missing degrees is fixed by
the incidence total and the blanks. Record the pointwise equality
when there is no slack, in particular throughout the 132-edge list. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

def DegreeBudget (A : SimpleGraph Point) (L : Point → Label) (e : ℕ) : Prop :=
  let used := fun x => (neighborsIn A univ x).card + max 1 (L x).card
  let total := 2*e + (∑ x, (L x).card) + (blank L).card
  (∀ x, used x ≤ 9) ∧ (∑ x, (9 - used x)) + total = 306 ∧
    (total = 306 → ∀ x, used x = 9)

theorem degree_budget {A : SimpleGraph Point} {L : Point → Label} {e : ℕ}
    (h : Rows A L) (m : mass A univ = 2*e) : DegreeBudget A L e := by
  let used := fun x => (neighborsIn A univ x).card + max 1 (L x).card
  have cap (x) : used x ≤ 9 := by
    have := h.thin.deg (mem_univ x)
    have := h.degree x
    unfold used
    omega
  have row (x) (_ : x ∈ univ) :
      (9 - used x) + (neighborsIn A univ x).card + (L x).card + zeroWt (L x).card = 9 := by
    have b := cap x
    unfold used at b ⊢
    unfold zeroWt
    split <;> omega
  have a := sum_congr (s₁ := univ) rfl row
  simp only [sum_add_distrib,empty_weight,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at a
  unfold mass at m
  refine ⟨cap,?_,?_⟩
  · change (∑ x, (9 - used x)) + (2*e + (∑ x, (L x).card) + (blank L).card) = 306
    omega
  intro total x
  change 2*e + (∑ x, (L x).card) + (blank L).card = 306 at total
  have upper := single_le_sum (s := univ) (f := fun y => 9 - used y)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  have := cap x
  change used x = 9
  omega

def EndpointDegrees (e : ℕ) (xs : List Counts) : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph e e X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ xs →
    Full39Shape L (blank L).card (once L).card (∑ x, (L x).card) →
    DegreeBudget r.graph L e → layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
theorem EndpointDegrees.reduce {e : ℕ} {xs : List Counts} (test : EndpointDegrees e xs) :
    EndpointTest e xs := by
  intro X r out L inv listed
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    exact ok.symm.trans (test X r out L inv listed (full39_shape long ok)
      (degree_budget (of_layer r ok) (r.mass_eq.trans (le_antisymm r.upper r.lower))))

end Erdos151.MarkSums
