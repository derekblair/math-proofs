import MathProofs.Erdos151.RamseyEnd132Short
import MathProofs.Erdos151.RamseyBlankCuts
import MathProofs.Erdos151.RamseySaturatedNeighbors
import MathProofs.Erdos151.RamseyCover75

/-! Keep the deletion bound throughout the endpoint tests. The
degree and contact constraints cut the list at 132 down to one. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

def Cuts76 (A : SimpleGraph Point) : Prop :=
  ∀ x, (neighborsIn A univ x).card = 7 → 152 ≤ mass A (dual A univ x)

theorem cuts76 {A : SimpleGraph Point} (h : Thin A univ 8) : Cuts76 A :=
  fun x d => h.seven76 (by simp) (mem_univ x) d

def Price39 (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  (∑ x, (L x).card) = 39 →
    (blank L).card = 3 ∧ gains A L + blankLoad A L ≤ 1 ∧
      2 ≤ ((blank L).filter (fullCut A)).card ∧
      (∀ x, (L x).card = 3 → (neighborsIn A univ x).card = 5) ∧
      ∀ x, (L x).card ≤ 1 → (neighborsIn A univ x).card = 8

theorem price39 {A : SimpleGraph Point} {L : Point → Label} (h : Rows A L)
    (p : PairFloors A L) (long : ∀ a, 6 ≤ (row L a).card)
    (few : (∑ x, (L x).card) = 39 → (blank L).card ≤ 3) : Price39 A L := by
  intro s
  have := few s
  obtain ⟨lo,hi⟩ := h.singleton_count
  have t : (blank L).card = 3 := by omega
  have b := cheap39 h p long t s
  exact ⟨t,b,blank_cuts h t b,tight_triples h (by omega),eight_at39 h (by omega)⟩

def Endpoint128 (e : ℕ) (xs : List Counts) : Prop :=
  ∀ (Y : Point → Finset Point) (r : ResidualGraph e e Y), ¬ Contains34 Y →
    ∀ M : Point → Label, PartnerInventory M (∑ i, (Y i).card) →
    ((blank M).card,(once M).card,∑ x, (M x).card) ∈ xs →
    Full39Shape M (blank M).card (once M).card (∑ x, (M x).card) →
    DegreeBudget r.graph M e → PairFloors r.graph M → RestorationBudget r.graph M →
    Cuts76 r.graph → Price39 r.graph M → SaturatedNeighbors r.graph M e →
    ((blank M).card = 2 → (once M).card = 24 → (∑ x, (M x).card) = 40 →
      weighted r.graph (fun x => extra (M x).card) ≤ 24) →
    layerTest 9 6 30 118 134 Y M false = false

set_option synthInstance.maxSize 2048 in
theorem Endpoint128.reduce {e : ℕ} {xs : List Counts} (test : Endpoint128 e xs) :
    EndpointGainTest e xs := by
  intro Y r out M inv listed shape degree p budget few
  cases ok : layerTest 9 6 30 118 134 Y M false with
  | false => rfl
  | true =>
    have h := of_layer r ok
    have long (a) := (inv.1.1.1.1.1 a).1
    have m := r.mass_eq.trans (le_antisymm r.upper r.lower)
    have cuts := cuts76 h.thin
    refine ok.symm.trans (test Y r out M inv listed shape degree p budget cuts
      (price39 h p long few) (saturated_neighbors h m degree cuts) ?_)
    intro t n s
    exact eight_double_weight h (by omega) (by omega) (by omega)

def only132 : List Counts := [(2,24,40)]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 600000 in
theorem reduce_only132 (test : Endpoint128 132 only132) : EndpointGainTest 132 deep132 := by
  intro Y r out M inv listed shape degree p budget few
  cases ok : layerTest 9 6 30 118 134 Y M false with
  | false => rfl
  | true =>
    have h := of_layer r ok
    have long (a) := (inv.1.1.1.1.1 a).1
    have m : mass r.graph univ = 264 := r.mass_eq.trans (le_antisymm r.upper r.lower)
    simp only [deep132,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with keep|short|full
    · exact ok.symm.trans (Endpoint128.reduce test Y r out M inv (List.mem_singleton.mpr keep)
        shape degree p budget few)
    · obtain ⟨t,n,s⟩ := (show (blank M).card = 3 ∧ (once M).card = 23 ∧
          (∑ x, (M x).card) = 39 by simpa only [Prod.mk.injEq] using short)
      exact (no_short132 h long degree p m t n s).elim
    obtain ⟨t,n,s⟩ := (show (blank M).card = 3 ∧ (once M).card = 24 ∧
        (∑ x, (M x).card) = 39 by simpa only [Prod.mk.injEq] using full)
    exact (no_full132 h long degree p t n s).elim

end Erdos151.MarkSums
