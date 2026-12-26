import MathProofs.Erdos151.RamseyRegular119
import MathProofs.Erdos151.RamseyFiveCost

/-! Combine the new edge floors with the contact counts. These are
sufficient finite tests, with no completeness assertion about the
family of critical graphs. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

def ContactInventory (L : Fin 34 → Finset (Fin 6)) (m : ℕ) : Prop :=
  LongInventory L m ∧
  (m = 238 → ∀ x, (L x).card ≤ 2) ∧
  ((blank L).card = 5 → (once L).card = 23 → 37 ≤ ∑ x, (L x).card) ∧
  ((blank L).card = 6 → (once L).card ≤ 21 ∧ ∀ i, (once L).card ≤ 18 + (group L i).card) ∧
  ((blank L).card = 7 → (once L).card ≤ 20 ∧ ∀ i, (once L).card ≤ 17 + (group L i).card) ∧
  ((blank L).card = 8 → (once L).card ≤ 18 ∧ (∀ i, (once L).card ≤ 15 + (group L i).card) ∧
    ((once L).card = 18 → (twice L).card ≤ 2 ∧ m ≤ 258))

theorem Frozen.contacts (ok : layerTest 9 6 30 118 134 X L false = true)
    (inv : LongInventory L (∑ x, (X x).card)) : ContactInventory L (∑ x, (X x).card) := by
  have r := residual_of_layer ok
  have h := of_layer r ok
  have c := covers_blanks ok
  obtain ⟨a,b,d⟩ := h.reserve_caps c
  refine ⟨inv,?_,h.five_short c (fun i => (inv.1.1 i).1),
    fun t => ⟨a t,h.six_reserve c t⟩,fun t => ⟨b t,h.seven_reserve c t⟩,
    fun t => ⟨d t,h.eight_reserve c t,fun p => ?_⟩⟩
  · intro m x
    have := r.at119.2 m x
    have := (conditions ok).1 x
    omega
  · have e := h.eight_hits c t p
    rw [r.mass_eq] at e
    exact e

def ShortContact34 : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 120 130 X → ¬ Contains34 X →
    ColorableNeeds 6 X → ∀ L : Fin 34 → Finset (Fin 6), ShortRows L →
      (∀ x, 0 < (L x).card) → Set.InjOn L ↑(nonprivate L) →
      ∀ w, (row L w).card = 5 → Four L w →
        38 ≤ ∑ z ∈ row L w, (X z).card → layerTest 9 6 30 117 130 X L = false

theorem ShortContact34.four (h : ShortContact34) : FourTest34 :=
  fun X r out c L data pos inj w five patterns high =>
    h X (r.short120 five high) out c L data pos inj w five patterns high

def ContactTest34 (lo hi : ℕ) : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph lo hi X → ¬ Contains34 X →
    ((∑ i, (X i).card) = 238 → ∀ x, (X x).card = 7) →
    ∀ L : Fin 34 → Finset (Fin 6), ContactInventory L (∑ i, (X i).card) →
      layerTest 9 6 30 118 134 X L false = false

theorem ContactTest34.inventory {lo hi prev} (h : ContactTest34 lo hi)
    (a : lo ≤ 119 ∨ lo ≤ prev) : InventoryTest34 prev hi := by
  intro X r out L inv
  have low := r.lower
  obtain ⟨r',reg⟩ := r.at119
  have low' := r'.lower
  have t : ResidualGraph lo hi X := ⟨r.loopless,r.edge,by omega,r.upper,r.cap⟩
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true => exact ok.symm.trans (h X t out reg L (contacts ok inv))

structure ContactTests34 : Prop where
  short : ShortContact34
  sparse : ContactTest34 119 130
  first : ContactTest34 131 131
  second : ContactTest34 132 132

theorem ContactTests34.inventory (h : ContactTests34) : InventoryTests34 :=
  ⟨h.short.four,h.sparse.inventory (.inl le_rfl),h.first.inventory (.inr le_rfl),
    h.second.inventory (.inr le_rfl)⟩

theorem bound_from_contacts {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : ContactTests34) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_inventory G hk n h t.inventory

theorem critical_from119 (cover : ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 119 132 X →
    ((∑ i, (X i).card) = 238 → ∀ x, (X x).card = 7) → Critical X → Contains34 X) :
    CriticalCover132 :=
  fun X r => cover X r.at119.1 r.at119.2

end Erdos151
