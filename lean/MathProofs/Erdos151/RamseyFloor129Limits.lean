import MathProofs.Erdos151.RamseyFloor128Limits
import MathProofs.Erdos151.RamseyCopy66
import MathProofs.Erdos151.RamseyLoss129Six
import MathProofs.Erdos151.RamseyGoodSixEdges

/-! The floor of 129 holds without marks. The higher deletion
floor at an eight uses the separate exclusion of base34 in the
three long tests. Keep the contact bound at each good six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Wide

def Cuts67 (A : SimpleGraph Point) : Prop :=
  ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x)

theorem cuts67 {X : Point → Finset Point} {lo hi : ℕ} (r : ResidualGraph lo hi X)
    (out : ¬ Contains34 X) : Cuts67 r.graph := by
  intro x d
  have size := dual_size (G := r.graph) (S := univ) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at size
  have := r.thin34.cut25_at_seven (mem_univ x) (by omega) (by omega)
  obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
  by_contra! low
  exact out (contains_of_cut r r.thin34 (v := x) ⟨d,by omega⟩)

theorem forty_through130 {A : SimpleGraph Point} {L : Point → Label}
    (cuts : Cuts67 A) (m : mass A univ ≤ 260) (price : Price39 A L)
    (floor : 39 ≤ ∑ x, (L x).card) : 40 ≤ ∑ x, (L x).card := by
  by_contra! small
  have many := (price (by omega)).2.2.1
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < ((blank L).filter (fullCut A)).card by omega)
  obtain ⟨d,eq⟩ := (mem_filter.mp i).2
  have := cuts x d
  omega

def Sparse129 : Prop :=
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
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem Sparse129.reduce (test : Sparse129) : Sparse128 := by
  intro X r out L inv pass contacts floor _ previous seven joint price _
  have low := r.thin34.floor129 (by simp)
  rw [r.mass_eq] at low
  let u : ResidualGraph 129 130 X := ⟨r.loopless,r.edge,low,r.upper,r.cap⟩
  have cuts := cuts67 r out
  have marks := forty_through130 cuts (r.mass_eq.le.trans r.upper) price floor
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test X u out L inv pass contacts previous seven cuts joint marks ?_)
    intro eq s
    have h := of_layer r ok
    have long (a) := (inv.1.1.1.1.1 a).1
    have m := r.mass_eq.trans eq
    exact ⟨six_blanks129 h joint.pairs long m cuts s,
      private_six129 h joint.pairs (covers_blanks ok) long m cuts s⟩

def DoubleContacts (A : SimpleGraph Point) (M : Point → Label) : Prop :=
  4 ≤ weighted A (fun x => extra (M x).card) ∧ 2 ≤ (GoodSix.good M).card ∧
    ∀ a ∈ GoodSix.good M, 2 ≤ links A (through M a) (twice M)

def Endpoint129 (e : ℕ) (xs : List Counts) : Prop :=
  ∀ (Y : Point → Finset Point) (r : ResidualGraph e e Y), ¬ Contains34 Y →
    ∀ M : Point → Label, PartnerInventory M (∑ i, (Y i).card) →
    ((blank M).card,(once M).card,∑ x, (M x).card) ∈ xs →
    Full39Shape M (blank M).card (once M).card (∑ x, (M x).card) →
    DegreeBudget r.graph M e → PairFloors r.graph M → RestorationBudget r.graph M →
    Cuts76 r.graph → Cuts67 r.graph → Price39 r.graph M → SaturatedNeighbors r.graph M e →
    ((blank M).card = 2 → (once M).card = 24 → (∑ x, (M x).card) = 40 →
      weighted r.graph (fun x => extra (M x).card) ≤ 24 ∧
        (e = 132 → DoubleContacts r.graph M)) →
    layerTest 9 6 30 118 134 Y M false = false

set_option synthInstance.maxSize 2048 in
theorem Endpoint129.reduce {e : ℕ} {xs : List Counts} (test : Endpoint129 e xs) :
    Endpoint128 e xs := by
  intro Y r out M inv listed shape degree p budget seven price sat upper
  cases ok : layerTest 9 6 30 118 134 Y M false with
  | false => rfl
  | true =>
    refine ok.symm.trans (test Y r out M inv listed shape degree p budget seven (cuts67 r out)
      price sat ?_)
    intro t n s
    refine ⟨upper t n s,?_⟩
    intro eq
    subst e
    have h := of_layer r ok
    have long (a) := (inv.1.1.1.1.1 a).1
    have m : mass r.graph univ = 264 := r.mass_eq.trans (le_antisymm r.upper r.lower)
    exact ⟨two_double_edges132 h long degree p m t n s,GoodSix.many h long s.le,
      fun _ i => GoodSix.incident h long degree p m t n s i⟩

end MarkSums
open MarkSums

theorem bound_from_floor129 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketContactTest 258) (sparse : Sparse129)
    (first : Endpoint129 131 gain131) (second : Endpoint129 132 only132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  refine bound_from_floor128 G hk n h ?_ (Sparse129.reduce sparse)
    (Endpoint129.reduce first) (Endpoint129.reduce second)
  intro A B z p _
  exact short p (p.thin.floor129 (by simp))

end Erdos151
