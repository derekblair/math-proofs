import MathProofs.Erdos151.RamseyFloor129Limits
import MathProofs.Erdos151.RamseyExcess93
import MathProofs.Erdos151.RamseyExcess93Sevens
import MathProofs.Erdos151.RamseySixPair93

/-! The order-33 floor applied after deleting a mark enters
the three long tests. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Wide

def ExcessSixLimits (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  mass A univ = 258 → (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74 →
    (∑ x, (L x).card) ≤ 44 ∧ (∀ x, 6 ≤ (neighborsIn A univ x).card) ∧
      sixes A = triples L ∧ (sevens A).card = 2

def Sparse117 : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 129 130 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    Pass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    ContactPass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    leafFiveLimits r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    Cuts76 r.graph → Cuts67 r.graph →
    JointLimits r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    40 ≤ (∑ x, (L x).card) →
    ((∑ x, (X x).card) = 258 → (∑ x, (L x).card) = 40 →
      (blank L).card ≤ 6 ∧ ((blank L).card = 6 → (once L).card ≤ 18)) →
    ((∑ x, (L x).card) ≤ 41 → (∑ x, (X x).card) + 2*(blank L).card ≤ 270) →
    SixPairFloor r.graph L → ExcessSixLimits r.graph L →
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
theorem Sparse117.reduce (test : Sparse117) : Sparse129 := by
  intro X r out L inv pass contacts previous seven cuts joint marks six
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    refine ok.symm.trans (test X r out L inv pass contacts previous seven cuts joint marks six
      (blank117 ok long) (six_pair_floor ok (residual_of_layer ok)) ?_)
    intro m excess
    have h := of_layer r ok
    exact ⟨Excess93.bound h m excess,Excess93.degrees h m cuts excess,
      Excess93.sixes_eq h m cuts excess marks,Excess93.two_sevens h m cuts excess marks⟩

def Endpoint117 (e : ℕ) (xs : List Counts) : Prop :=
  ∀ (Y : Point → Finset Point) (r : ResidualGraph e e Y), ¬ Contains34 Y →
    ∀ M : Point → Label, PartnerInventory M (∑ i, (Y i).card) →
    ((blank M).card,(once M).card,∑ x, (M x).card) ∈ xs →
    Full39Shape M (blank M).card (once M).card (∑ x, (M x).card) →
    DegreeBudget r.graph M e → PairFloors r.graph M → RestorationBudget r.graph M →
    Cuts76 r.graph → Cuts67 r.graph → Price39 r.graph M → SaturatedNeighbors r.graph M e →
    ((blank M).card = 2 → (once M).card = 24 → (∑ x, (M x).card) = 40 →
      weighted r.graph (fun x => extra (M x).card) ≤ 24 ∧
        (e = 132 → DoubleContacts r.graph M)) →
    SixPairFloor r.graph M →
    ((∑ x, (M x).card) ≤ 41 → (∑ x, (Y x).card) + 2*(blank M).card ≤ 270) →
    (e = 132 → (blank M).card = 2 → (once M).card = 24 → (∑ x, (M x).card) = 40 →
      SixContacts r.graph M) →
    layerTest 9 6 30 118 134 Y M false = false

set_option synthInstance.maxSize 2048 in
theorem Endpoint117.reduce {e : ℕ} {xs : List Counts} (test : Endpoint117 e xs) :
    Endpoint129 e xs := by
  intro Y r out M inv listed shape degree p budget seven cuts price sat upper
  cases ok : layerTest 9 6 30 118 134 Y M false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    have floor : SixPairFloor r.graph M := six_pair_floor ok (residual_of_layer ok)
    refine ok.symm.trans (test Y r out M inv listed shape degree p budget seven cuts price sat
      upper floor (blank117 ok long) ?_)
    intro eq t n s
    subst e
    have m : mass r.graph univ = 264 := r.mass_eq.trans (le_antisymm r.upper r.lower)
    exact six_contacts (of_layer r ok) p floor m t n s

end MarkSums
open MarkSums

theorem bound_from_floor117 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketContactTest 258) (sparse : Sparse117)
    (first : Endpoint117 131 gain131) (second : Endpoint117 132 only132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  exact bound_from_floor129 G hk n h short (Sparse117.reduce sparse)
    (Endpoint117.reduce first) (Endpoint117.reduce second)

end Erdos151
