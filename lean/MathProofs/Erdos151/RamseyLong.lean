import MathProofs.Erdos151.RamseyDouble
import MathProofs.Erdos151.RamseyPartialBasis

/-! The remaining tests use only six rows of length at least six,
apart from the small saturated cases. -/
open Finset
namespace Erdos151

/-- An explicit filter on the mark frequencies. At 132 edges there
are two to six empty labels and at least twenty singleton labels. -/
def LongRows (L : Fin 34 → Finset (Fin 6)) (m : ℕ) : Prop :=
  (∀ a, 6 ≤ (Frozen.row L a).card ∧ (Frozen.group L a).card ≤ 4) ∧
  (Frozen.blank L).card ≤ 8 ∧
  m + (∑ x, (L x).card) + (Frozen.blank L).card ≤ 306 ∧
  m ≤ 238 + (Frozen.blank L).card + (Frozen.once L).card ∧
  m ≤ 256 + (Frozen.blank L).card + (Frozen.rich L).card

def LongTest (lo hi : ℕ) : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph lo hi X → ¬ Listed more34 X → ¬ Listed five34 X →
    ((∑ i, (X i).card) ≤ 260 → ¬ Contains34 X) →
    ∀ L : Fin 34 → Finset (Fin 6), LongRows L (∑ i, (X i).card) →
      layerTest 9 6 30 118 134 X L false = false

structure ReducedFrozen34 : Prop where
  saturated : SmallSaturated34
  sparse : LongTest 118 130
  first : LongTest 131 131
  second : LongTest 132 132

theorem SmallSaturated34.filter {X : Fin 34 → Finset (Fin 34)}
    {L : Fin 34 → Finset (Fin 6)} (t : SmallSaturated34)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    LongRows L (∑ i, (X i).card) := by
  have r := residual_of_layer ok
  have h := Frozen.of_layer r ok
  rw [← r.mass_eq]
  refine ⟨fun a => ⟨t.long_rows ok a,h.private_cap a⟩,?_,h.budget,?_,h.rich_lower⟩
  · have := h.blanks.excludes (ramsey_four _)
    omega
  · rw [Frozen.once,card_biUnion (Frozen.group_partition L)]
    exact h.mass_private

theorem ReducedFrozen34.frozen (t : ReducedFrozen34) : Frozen34 := by
  intro X r out L
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have rows := t.saturated.filter ok
    apply ok.symm.trans
    by_cases known : Listed more34 X
    · exact reject_more34 known
    by_cases five : Listed five34 X
    · exact reject_five34 five
    obtain ⟨_,even⟩ := mass_even r.graph univ
    rw [r.mass_eq] at even
    by_cases small : (∑ i, (X i).card) ≤ 260
    · exact t.sparse X ⟨r.loopless,r.edge,r.lower,small,r.cap⟩ known five out L rows
    by_cases first : (∑ i, (X i).card) = 262
    · exact t.first X ⟨r.loopless,r.edge,by omega,by omega,r.cap⟩ known five out L rows
    by_cases second : (∑ i, (X i).card) = 264
    · exact t.second X ⟨r.loopless,r.edge,by omega,by omega,r.cap⟩ known five out L rows
    exact t.saturated.reject_133 (by omega)

theorem Census34.reduced (c : Census34) (a : LongTest 131 131) (b : LongTest 132 132) :
    ReducedFrozen34 :=
  ⟨c.small_saturated,fun _ r _ _ out => (out r.upper (c.contains r)).elim,a,b⟩

theorem bound_from_long_rows {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : ReducedFrozen34) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_frozen G hk n h t.frozen

end Erdos151
