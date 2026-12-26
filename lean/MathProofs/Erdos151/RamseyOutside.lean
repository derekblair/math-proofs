import MathProofs.Erdos151.RamseyShort
import MathProofs.Erdos151.RamseyCatalog
import MathProofs.Erdos151.RamseyLast

/-! Every residual with the certified spanning subgraph is now
eliminated through 132 edges. The remaining tests can all assume
absence of this subgraph. -/
open Finset
namespace Erdos151

theorem reject_base132 {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (base : Contains34 X) (bound : (∑ i, (X i).card) ≤ 264) :
    layerTest 9 6 30 118 134 X L false = false := by
  by_cases low : (∑ i, (X i).card) ≤ 260
  · exact reject_frozen base low
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    obtain ⟨F,s,e,p,c⟩ := extra_pairs34 (residual_of_layer ok) base
    apply ok.symm.trans
    rcases (show F.length = 2 ∨ F.length = 3 by omega) with n|n
    · exact coversExtras_sound twoExtra34_good twoExtra34_cover s n X p c L
    · exact coversExtras_sound (threeExtra34_good excludeBranch51) threeExtra34_cover s n X p c L

def Outside34 (lo hi : ℕ) : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph lo hi X → ¬ Contains34 X →
    ∀ L : Fin 34 → Finset (Fin 6), LongRows L (∑ i, (X i).card) →
      layerTest 9 6 30 118 134 X L false = false

theorem Outside34.longTest {lo hi : ℕ} (h : Outside34 lo hi) (small : hi ≤ 132) :
    LongTest lo hi := by
  intro X r _ _ _ L rows
  by_cases base : Contains34 X
  · exact reject_base132 base (by have := r.upper; omega)
  · exact h X r base L rows

theorem ShortTest34.saturated (short : ShortTest34) (rest : Outside34 118 130) :
    SmallSaturated34 := by
  intro X r missing color L
  cases ok : layerTest 9 6 30 117 130 X L with
  | false => rfl
  | true =>
    by_cases long : ∀ a, 6 ≤ (Frozen.row L a).card
    · have f := saturated_relax r ok
      exact f.symm.trans (rest X r missing L (long_of_lengths f long))
    · push Not at long
      obtain ⟨a,m⟩ := long
      exact ok.symm.trans (short X r missing color L (short_of_lengths r ok m))

structure OutsideTests34 : Prop where
  short : ShortTest34
  sparse : Outside34 118 130
  first : Outside34 131 131
  second : Outside34 132 132

theorem OutsideTests34.reduced (t : OutsideTests34) : ReducedFrozen34 :=
  ⟨t.short.saturated t.sparse,t.sparse.longTest (by decide),t.first.longTest (by decide),
    t.second.longTest (by decide)⟩

/-- A sufficient, label-free alternative. It suffices to check critical
graphs. No assertion about the completeness of a census is used. -/
def CriticalCover132 : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 118 132 X → Critical X → Contains34 X

theorem CriticalCover132.contains (h : CriticalCover132)
    {X : Fin 34 → Finset (Fin 34)} {lo hi : ℕ} (r : ResidualGraph lo hi X)
    (low : 118 ≤ lo) (high : hi ≤ 132) : Contains34 X := by
  have r' : ResidualGraph 118 132 X := ⟨r.loopless,r.edge,by have := r.lower; omega,
    by have := r.upper; omega,r.cap⟩
  obtain ⟨Y,s,m⟩ := exists_minimal_le_of_wellFoundedLT (ResidualGraph 118 132) X r'
  obtain ⟨p,sub⟩ := h Y m.1 (minimal_critical.mp m).2
  exact ⟨p,fun i j e => s (p i) (sub i j e)⟩

theorem CriticalCover132.tests (h : CriticalCover132) : OutsideTests34 := by
  have each {lo hi} (a : 118 ≤ lo) (b : hi ≤ 132) : Outside34 lo hi :=
    fun _ r out => (out (h.contains r a b)).elim
  exact ⟨fun _ r out => (out (h.contains r le_rfl (by decide))).elim,each le_rfl (by decide),
    each (by decide) (by decide),each (by decide) le_rfl⟩

theorem bound_from_outside {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : OutsideTests34) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_long_rows G hk n h t.reduced

theorem bound_from_critical {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (c : CriticalCover132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_outside G hk n h c.tests

end Erdos151
