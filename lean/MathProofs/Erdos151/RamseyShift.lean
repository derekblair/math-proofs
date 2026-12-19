import MathProofs.Erdos151.RamseyRebuild

/-! A five-element row certifies a second degree-six vertex. Moving the
root there gives a saturated test with at most 130 residual edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

/-- The saturated small cases, minus certified supergraphs. -/
def SmallSaturated34 : Prop :=
  ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 118 130 X → ¬ Contains34 X →
    ColorableNeeds 6 X → ∀ L : Fin 34 → Finset (Fin 6), layerTest 9 6 30 117 130 X L = false

theorem Census34.small_saturated (c : Census34) : SmallSaturated34 :=
  fun _ r out => (out (c.contains r)).elim

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v w : V}

theorem SmallSaturated34.dense (t : SmallSaturated34) [Fintype V] (h : Saturated G S 9)
    (n : S.card = 41) (m : v ∈ S) (d : (neighborsIn G S v).card = 6) :
    262 ≤ mass G (dual G S v) := by
  by_contra! low
  have q : (dual G S v).card = 34 := by have := dual_size (G := G) m; omega
  have b := (edge_bounds 8 (by decide) (h.toThin.away m)).2
  rw [q] at b
  change 236 ≤ mass G (dual G S v) at b
  obtain ⟨_,even⟩ := mass_even G (dual G S v)
  apply h.extension (a := 117) (b := 130) m q d (fun _ => h.min41 n)
    ramsey_eight_counting (by omega) (by omega)
  intro X L
  cases ok : layerTest 9 6 30 117 130 X L with
  | false => rfl
  | true =>
    by_cases inside : Contains34 X
    · exact ok.symm.trans (reject34 inside _)
    exact ok.symm.trans (t X (residual_of_layer ok).floor inside (needs_of_layer ok) L)

/-- Missing edges at w are already covered before saturating the root v.
In particular the neighbor degree sum at w is at least fifty. -/
theorem Thin.six_neighbor (h : Thin G S 9) (n : S.card = 41) (c : CoversAway G S v)
    (m : v ∈ S) (u : w ∈ S) (e : G.Adj v w) (d : (neighborsIn G S w).card = 6) :
    50 ≤ rowsum G S w := by
  have empty : distant G S w = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x p
    obtain ⟨i,f⟩ := mem_filter.mp p
    obtain ⟨mx,ne,wx⟩ := mem_dual.mp i
    have xv : x ≠ v := by rintro rfl; exact wx e.symm
    obtain ⟨z,mz,wz,xz⟩ := c u mx e.ne.symm xv ne.symm wx
    have := card_pos.mpr (show (label G S w x).Nonempty from
      ⟨z,mem_label.mpr ⟨mz,wz,xz⟩⟩)
    omega
  have a := h.unsaturated_count u
  have b := h.private_total u
  have := dual_size (G := G) u
  rw [empty,card_empty,d] at a
  rw [d] at b
  omega

/-- If v keeps degree six, the opposite-root bound applies. Otherwise
the row sum at w grows strictly, forcing the small range there. -/
theorem SmallSaturated34.separate (t : SmallSaturated34) [Fintype V]
    (h : Thin G S 9) (n : S.card = 41) (c : CoversAway G S v)
    (m : v ∈ S) (dv : (neighborsIn G S v).card = 6)
    (u : w ∈ S) (e : G.Adj v w) (d : (neighborsIn G S w).card = 6) : False := by
  obtain ⟨F,le,sat⟩ := h.saturate_ext
  have sub (x) : neighborsIn G S x ⊆ neighborsIn F S x :=
    fun _ i => mem_neighbors.mpr ⟨(mem_neighbors.mp i).1,le (mem_neighbors.mp i).2⟩
  have fixed : neighborsIn F S w = neighborsIn G S w := by
    apply Subset.antisymm _ (sub _)
    intro x i
    obtain ⟨mx,wx⟩ := mem_neighbors.mp i
    apply mem_neighbors.mpr
    refine ⟨mx,?_⟩
    by_contra no
    have xv : x ≠ v := by rintro rfl; exact no e.symm
    obtain ⟨z,mz,wz,xz⟩ := c u mx e.ne.symm xv wx.ne no
    exact sat.tf u mx mz wx (le wz) (le xz)
  have dw : (neighborsIn F S w).card = 6 := by rw [fixed,d]
  have b := t.dense sat n u dw
  by_cases eq : (neighborsIn F S v).card = 6
  · have a := t.dense sat n m eq
    have z := sat.toThin.opposite_bound n m (by omega) u (le e)
    omega
  have inc : rowsum G S w < rowsum F S w := by
    unfold rowsum
    rw [fixed]
    exact sum_lt_sum (fun x _ => card_le_card (sub x))
      ⟨v,mem_neighbors.mpr ⟨m,e.symm⟩,by have := card_le_card (sub v); omega⟩
  have a := h.six_neighbor n c m u e d
  have o := sat.toThin.outside_root n u
  have split := sat.toThin.mass_split u
  omega


theorem SmallSaturated34.long_rows (t : SmallSaturated34)
    {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (ok : layerTest 9 6 30 118 134 X L false = true) (a : Fin 6) :
    6 ≤ (Frozen.row L a).card := by
  have r := residual_of_layer ok
  have low : 6 ≤ (Frozen.row L a).card + 1 := by
    exact (Frozen.conditions ok).2.2.2.2.1 a
  by_contra! small
  have n : (univ : Finset (Fin 34 ⊕ Option (Fin 6))).card = 41 := by simp
  exact t.separate (w := Sum.inr (some a)) (Frozen.rebuild_thin ok r) n (Frozen.rebuild_cover ok r)
    (mem_univ _) (Frozen.root_data r L).1 (mem_univ _) trivial
    (by rw [Frozen.mark_degree]; omega)

end Erdos151
