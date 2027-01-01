"""Isolated endpoint application. Reuse the exact definitions of the previous replay."""

if __name__ == '__main__':
    print(r"""import MathProofs.Erdos151.RamseyWeak106
import MathProofs.Erdos151.RamseyFew107
import MathProofs.Erdos151.RamseyWitness107

noncomputable section
open Finset
open scoped Classical
namespace Erdos151

theorem few107 : Weak106.Few :=
  fun _ h m _ seven eight => Few107.few h m seven eight

namespace MarkSums
open Endpoint100
open CutFloor104 (Next)

set_option synthInstance.maxSize 2048 in
theorem endpoint131_107 (base : Tied105) (more : Next 55) (orders : Orders106)
    (outside : Endpoint117 131 other) (rest : Endpoint117 131 remaining) :
    Endpoint117 131 forty131 :=
  endpoint131_two few107 base more orders outside rest

open Frozen (blank once)
open Parity104 (deg load)
open Loss105 (below)

def two107 : List Counts := [(2,23,41),(2,24,41)]
def three107 : List Counts := [(3,21,41),(3,22,41)]
def seven107 : List Counts :=
  [(0,24,44),(1,23,43),(1,24,42),(1,24,43),(2,22,42),(2,23,42),(2,24,42)]

theorem split107 : ∀ z ∈ remaining, z ∈ two107 ∨ z ∈ three107 ∨ z ∈ seven107 := by
  decide +kernel

/- This is where the external inventory and restoration tests enter.
They must either exclude a passing layer or exhibit an unpaid set D. -/
def Targets107 : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 131 131 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ two107 →
    layerTest 9 6 30 118 134 X L false = true →
    Loss105.Bound r.graph → DegreeBudget r.graph L 131 → PairFloors r.graph L →
    ∃ (x : Point) (D : Finset Point), deg r.graph x = 6 ∧ D ⊆ (below r.graph).erase x ∧
      (∀ z ∈ D, z ∉ X x ∧ Disjoint (L x) (L z) ∧
        ∀ y ∈ below r.graph, y ∈ X x → y ∉ X z) ∧
      (let H := univ \ below r.graph
       (∑ y ∈ H, load r.graph y) < 2 * H.card + D.card)

set_option synthInstance.maxSize 2048 in
theorem endpoint131_rows (base : Tied105) (more : Next 55) (orders : Orders106)
    (outside : Endpoint117 131 other) (six : SixFloor104) (targets : Targets107)
    (three : Endpoint117 131 three107) (seven : Endpoint117 131 seven107) :
    Endpoint117 131 forty131 := by
  refine endpoint131_107 base more orders outside ?_
  intro X r out L inv listed shape degree p budget cut old price sat upper floor charge contacts
  rcases split107 _ listed with i|i|i
  · cases ok : layerTest 9 6 30 118 134 X L false with
    | false => rfl
    | true =>
      have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
      have firstCut : Copy67 := copy105 base
      have nextCut : Endpoint99.At131 := fun s v c => CutFloor104.next_cut more s v c
      have eight : CutFloor103.At r.graph 8 138 := by
        intro x d
        have := firstCut.cuts_of_floor r old out x d
        obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
        by_contra! small
        exact out (nextCut r x ⟨d,by omega⟩)
      have h := Loss105.bound r.thin34 m (six r out) cut eight
      obtain ⟨x,D,sixX,low,miss,short⟩ := targets X r out L inv i ok h degree p
      exact (not_lt_of_ge (Witness107.layer r ok h.two sixX low miss) short).elim
  · exact three X r out L inv i shape degree p budget cut old price sat upper floor charge contacts
  exact seven X r out L inv i shape degree p budget cut old price sat upper floor charge contacts

end MarkSums
end Erdos151""")
