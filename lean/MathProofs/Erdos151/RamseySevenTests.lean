import MathProofs.Erdos151.RamseySevenTwos
import MathProofs.Erdos151.RamseyBase131

/-! Transfer the remaining seven-blank coverage to both long-row fields. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

def Frozen.SevenTriple (L : Fin 34 → Finset (Fin 6)) : Prop :=
  (blank L).card = 7 ∧ (once L).card = 19 ∧ (∑ x, (L x).card) = 37

def PartnerTestSeven (lo hi : ℕ) : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ∀ r : ResidualGraph lo hi X, ¬ Contains34 X →
    ((∑ i, (X i).card) = 238 → (∀ x, (X x).card = 7) ∧
      ∀ v, Sharp26 r.graph (dual r.graph univ v)) →
    ∀ L : Fin 34 → Finset (Fin 6), PartnerInventory L (∑ i, (X i).card) →
      ¬ Frozen.BaseTriple L → ¬ Frozen.SevenTriple L →
      layerTest 9 6 30 118 134 X L false = false

theorem PartnerTestSeven.base {lo hi : ℕ} (hhi : hi ≤ 131)
    (h : Cnt.Covered37) (t : PartnerTestSeven lo hi) : PartnerTestBase lo hi := by
  intro X r out reg L inv hb
  by_cases hs : Frozen.SevenTriple L
  · obtain ⟨b, p, s⟩ := hs
    cases ok : layerTest 9 6 30 118 134 X L false with
    | false => rfl
    | true =>
      have hm : (∑ i, (X i).card) ≤ 262 := by
        have hu := r.upper
        omega
      exact (h.no_labeling ok hm (fun i => (inv.1.1.1.1.1 i).1) b p s).elim
  · exact t X r out reg L inv hb hs

structure SevenTests34 : Prop where
  coverage : Cnt.LastTwo37
  short : OrientedShort34
  sparse : PartnerTestSeven 119 130
  first : PartnerTestSeven 131 131
  second : PartnerTestOpen 132 132

theorem SevenTests34.base (t : SevenTests34) : BaseTests34 :=
  ⟨t.short, t.sparse.base (by norm_num) t.coverage.covered,
    t.first.base le_rfl t.coverage.covered, t.second⟩

theorem bound_from_seven {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : SevenTests34) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_base G hk n h t.base

end Erdos151
