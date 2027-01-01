"""Isolated endpoint reduction allowing sixes with no low neighbor."""

if __name__ == '__main__':
    print(r"""import MathProofs.Erdos151.RamseyFinish107

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Endpoint100
open CutFloor104 (Next)
open Frozen (blank once)
open Parity104 (deg load)
open Loss105 (below)

theorem limits108 (base : Tied105) (more : Next 55) {X : Point → Finset Point}
    (r : ResidualGraph 131 131 X) (out : ¬ Contains34 X)
    (seven : Cuts76 r.graph) (old : Cuts67 r.graph) : Weak106.Limits r.graph := by
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  have firstCut : Copy67 := copy105 base
  have nextCut : Endpoint99.At131 := fun s v c => CutFloor104.next_cut more s v c
  have eight : CutFloor103.At r.graph 8 138 := by
    intro x d
    have := firstCut.cuts_of_floor r old out x d
    obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
    by_contra! small
    exact out (nextCut r x ⟨d,by omega⟩)
  exact (Weak106.limits few107 r.thin34 m seven eight).2

/- The finite search must supply targets even when the six is isolated
in the low graph. Only sevens have a required low neighbor. -/
def TargetsOn108 (profiles : List Counts) : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 131 131 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ profiles →
    layerTest 9 6 30 118 134 X L false = true →
    Weak106.Limits r.graph → DegreeBudget r.graph L 131 → PairFloors r.graph L →
    ∃ (x : Point) (D : Finset Point), deg r.graph x = 6 ∧ D ⊆ (below r.graph).erase x ∧
      (∀ z ∈ D, z ∉ X x ∧ Disjoint (L x) (L z) ∧
        ∀ y ∈ below r.graph, y ∈ X x → y ∉ X z) ∧
      (let H := univ \ below r.graph
       (∑ y ∈ H, load r.graph y) < 2 * H.card + D.card)

set_option synthInstance.maxSize 2048 in
theorem rows_of_targets108 (base : Tied105) (more : Next 55) {profiles : List Counts}
    (targets : TargetsOn108 profiles) : Endpoint117 131 profiles := by
  intro X r out L inv listed shape degree p budget seven old price sat upper floor charge contacts
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have h := limits108 base more r out seven old
    obtain ⟨x,D,sixX,low,miss,short⟩ := targets X r out L inv listed ok h degree p
    exact (not_lt_of_ge (Witness107.layer r ok h.two sixX low miss) short).elim

abbrev Targets108 := TargetsOn108 two107

set_option synthInstance.maxSize 2048 in
theorem endpoint131_rows108 (base : Tied105) (more : Next 55) (orders : Orders106)
    (outside : Endpoint117 131 other) (targets : Targets108)
    (three : Endpoint117 131 three107) (seven : Endpoint117 131 seven107) :
    Endpoint117 131 forty131 := by
  have two : Endpoint117 131 two107 := rows_of_targets108 base more targets
  refine endpoint131_107 base more orders outside ?_
  intro X r out L inv listed shape degree p budget cut old price sat upper floor charge contacts
  rcases split107 _ listed with i|i|i
  · exact two X r out L inv i shape degree p budget cut old price sat upper floor charge contacts
  · exact three X r out L inv i shape degree p budget cut old price sat upper floor charge contacts
  exact seven X r out L inv i shape degree p budget cut old price sat upper floor charge contacts

end Erdos151.MarkSums""")
