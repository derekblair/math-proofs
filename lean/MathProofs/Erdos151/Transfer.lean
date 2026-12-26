import MathProofs.Erdos151.RamseyEdges

/-! Use the 30-vertex bound twice in the noncolorable cases. This
leaves just the 41-vertex bound for the short plans, and no external
Ramsey input at all when the ambient order is at least 67. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {k : ℕ} {v x y w : V}

variable [Fintype V] {F : SimpleGraph V} {R : Finset V}

theorem ten_of_uncolored (hk : G.CliqueFree 4)
    (size : 41 ≤ R.card) (c : ¬ ColorableOn G R) : FreeIn G R 10 := by
  by_contra bad
  have cap := degree_cap (k := 9) hk bad
  obtain ⟨Q,core,supp⟩ := core_on c
  obtain ⟨u,v,e,thick⟩ := core.thick
  have big : 3 ≤ (neighborsIn G R u ∩ neighborsIn G R v).card :=
    thick.trans (card_le_card (common_subset core supp u v))
  have a := cap u
  have b := cap v
  obtain ⟨U,s,l,n,_⟩ := two_anchors core hk supp e
  exact bad (free_two (supp e) (supp e.symm) e.ne s l
    (free_eight hk (ramsey_eight_counting U) (by omega)))

theorem eleven_of_uncolored (hk : G.CliqueFree 4) (bd : Bounded G)
    (size : 48 ≤ R.card) (c : ¬ ColorableOn G R) : FreeIn G R 11 := by
  by_contra bad
  have cap := degree_cap (k := 10) hk bad
  obtain ⟨Q,core,supp⟩ := core_on c
  obtain ⟨u,v,e,high⟩ := core.high hk bd
  have big : 4 ≤ (neighborsIn G R u ∩ neighborsIn G R v).card :=
    high.trans (card_le_card (common_subset core supp u v))
  have a := cap u
  have b := cap v
  obtain ⟨U,s,l,n,z,hz,f⟩ := two_anchors core hk supp e
  have sizeU : 36 ≤ U.card := by omega
  apply bad
  apply free_two (supp e) (supp e.symm) e.ne s l
  by_cases col : ColorableOn G U
  · have lose := core.lone_bound hk f.symm s supp
    have dz := cap z
    have deg := protected_degree core bd (mem_insert_self _ _) l hz f
    obtain ⟨I,i,t,j⟩ := protected_residual (d := U.card - 30) (by omega)
      (ramsey_eight_counting U) col hz (by omega)
    exact ⟨I,i,t.ge,j⟩
  · exact uncolored_nine_from hk (by decide : 3 ≤ 30) ramsey_eight_counting sizeU col

theorem detailed_plan (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G) :
    DetailedPlan G F :=
  Classical.byContradiction fun no => (Tight.mk hk bd core no).impossible

theorem cut_plan (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G) : CutPlan G F :=
  (detailed_plan core hk bd).forget

theorem finish_cut {r : ℕ} (hk : G.CliqueFree 4) (bd : Bounded G) (core : Core G F)
    (minR : 41 ≤ r) (n : r + 22 ≤ Fintype.card V)
    (ram : ∀ U : Finset V, RamseyOn U r 10) : HasFree G 13 := by
  cases cut_plan core hk bd with
  | pair u v z U e l hz f _ size =>
    have eleven : FreeIn G U 11 := by
      by_cases c : ColorableOn G U
      · have deg := protected_degree core bd (mem_insert_self _ _) l hz f
        have lone := core.lone_bound hk f.symm (subset_univ U) (fun _ _ _ => mem_univ _)
        have := bd z
        obtain ⟨I,i,t,j⟩ := protected_residual (d := U.card - r) (by omega)
          (ram U) c hz (by omega)
        exact ⟨I,i,t.ge,j⟩
      · exact eleven_of_uncolored hk bd (by omega) c
    obtain ⟨I,i,t,j⟩ := eleven
    obtain ⟨ok,sz⟩ := glue G l i j
    rw [card_pair_eq_two_iff.mpr e.ne] at sz
    exact ⟨{u,v} ∪ I,by omega,ok⟩
  | star A U a l _ size =>
    have ten : FreeIn G U 10 := by
      by_cases c : ColorableOn G U
      · exact colored_free (ram U) (by omega) c
      · exact ten_of_uncolored hk (by omega) c
    obtain ⟨I,i,t,j⟩ := ten
    obtain ⟨ok,sz⟩ := glue G l i j
    exact ⟨A ∪ I,by omega,ok⟩

/-- Keep the free set available for transfer to a larger host. -/
theorem free_of_core_case (G : SimpleGraph V) (hk : G.CliqueFree 4) (h : Forces V 13)
    (handle : ∀ F : SimpleGraph V, Bounded G → Core G F → HasFree G 13) :
    HasFree G 13 := by
  by_cases bd : Bounded G
  · by_cases c : ColorableOn G univ
    · exact colorable_case h c
    obtain ⟨Q,core⟩ := select_core G c
    exact handle Q bd core
  · unfold Bounded at bd
    obtain ⟨b,hb⟩ := not_forall.mp bd
    exact ⟨neighborsIn G univ b,by omega,neighborhood_free G hk univ b⟩

theorem transversal_of_core_case (G : SimpleGraph V) (hk : G.CliqueFree 4) (h : H13 V)
    (handle : ∀ F : SimpleGraph V, Bounded G → Core G F → HasFree G 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_bound G (free_of_core_case G hk h.1 handle)

theorem bound_from_67 (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 67 ≤ Fintype.card V) (h : H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_of_core_case G hk h fun _ bd core =>
    finish_cut hk bd core (by decide : 41 ≤ 45) n ramsey_ten_counting

end Erdos151
