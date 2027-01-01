import MathProofs.Erdos151.RamseyStageBridge99
import MathProofs.Erdos151.RamseyRemaining
import MathProofs.Erdos151.RamseyShort

/-! Under the unmarked copy test at 67, the two score tests at 68
are equivalent to the census through 130. At the next two budgets,
a graph without a copy has a large critical spanning subgraph. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Window96

theorem census_iff_windows (copy : MarkSums.Copy67) :
    Census34 ↔ Copy68At through76 ∧ NoHigh := by
  constructor
  · intro census
    have contains {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph 130 130 X) :
        Contains34 X := census.contains ⟨r.loopless,r.edge,
      le_trans (by decide : 2*118 ≤ 2*130) r.lower,r.upper,r.cap⟩
    constructor
    · intro X r _ _ _
      exact contains r
    intro X r x d m high _ _ _
    exact no_high_copy r d m high (contains r)
  rintro ⟨low,high⟩ X minimal
  have r := minimal.1
  by_contra out
  have t : ResidualGraph 130 130 X := ⟨r.loopless,r.edge,copy.lower r out,r.upper,r.cap⟩
  have m : mass t.graph univ = 260 := t.mass_eq.trans (le_antisymm t.upper t.lower)
  have count := t.thin34.many_cuts68 (by simp) m (fun x _ => copy.cuts t out x)
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (univ.filter (cut68 t.graph univ)).card by omega)
  have cut := (mem_filter.mp i).2
  exact out (cover_cut high t x cut.1 cut.2 (low t x cut))

open ActiveCuts.RowMasks.CutSearch in
theorem census_of_stages
    (copy : Rank99.Stages (Fin 34) 6 25 67 6 Window94.outer
      (fun g => Positive97.Free99.Excluded g ∨ Positive97.Covered g))
    (small : Rank99.Stages (Fin 34) 6 25 68 10 through76 actual)
    (large : ∀ p ∈ above76, highStage p.1 p.2) : Census34 :=
  (census_iff_windows (MarkSums.Copy67.of_stages copy)).mpr
    ⟨low_of_stages small,noHigh_of_stages large⟩

theorem Census34.short99 (c : Census34) : ShortTest34 :=
  fun _ r out => (out (c.contains r)).elim

theorem Census34.sparse99 (c : Census34) : MarkSums.Sparse94 := by
  intro X r out
  exact (out (c.contains ⟨r.loopless,r.edge,
    le_trans (by decide : 2*118 ≤ 2*129) r.lower,r.upper,r.cap⟩)).elim

variable {X : Fin 34 → Finset (Fin 34)} {e : ℕ}

theorem Census34.critical_inside (c : Census34) (r : ResidualGraph 118 e X)
    (out : ¬ Contains34 X) :
    ∃ Y ≤ X, ResidualGraph 131 e Y ∧ Critical Y ∧ ¬ Contains34 Y := by
  obtain ⟨Y,s,m⟩ := exists_minimal_le_of_wellFoundedLT (ResidualGraph 118 e) X r
  have t := m.1
  have no : ¬ Contains34 Y := by
    rintro ⟨p,h⟩
    exact out ⟨p,fun i j a => s (p i) (h i j a)⟩
  refine ⟨Y,s,⟨t.loopless,t.edge,?_,t.upper,t.cap⟩,(minimal_critical.mp m).2,no⟩
  obtain ⟨k,hk⟩ := mass_even t.graph univ
  rw [t.mass_eq] at hk
  by_contra! small
  exact no (c.contains ⟨t.loopless,t.edge,t.lower,by omega,t.cap⟩)

theorem Census34.at131 (c : Census34) (r : ResidualGraph 131 131 X)
    (out : ¬ Contains34 X) : Critical X := by
  have wide : ResidualGraph 118 131 X := ⟨r.loopless,r.edge,
    le_trans (by decide : 2*118 ≤ 2*131) r.lower,r.upper,r.cap⟩
  obtain ⟨Y,s,t,crit,_⟩ := c.critical_inside wide out
  have eq : Y = X := by
    funext i
    refine eq_of_subset_of_card_le (s i) ?_
    by_contra! less
    have bad := sum_lt_sum (s := univ) (fun j _ => card_le_card (s j)) ⟨i,mem_univ i,less⟩
    exact (not_lt_of_ge (le_trans r.upper t.lower)) bad
  exact eq ▸ crit

end Erdos151
