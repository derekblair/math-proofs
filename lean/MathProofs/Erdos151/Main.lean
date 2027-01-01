import MathProofs.Erdos151.RamseyPartnerTests
import MathProofs.Erdos151.RamseyFloorLift
import MathProofs.Erdos151.RamseySilentClasses
import MathProofs.Erdos151.RamseyProfiles
import MathProofs.Erdos151.RamseyCountEnum
import MathProofs.Erdos151.RamseyCountLabels
import MathProofs.Erdos151.RamseyLiveSix

/-!
The order-free results bound_h13, bound_of_pair_or_link and
bound_of_live_five, together with bound_of_four_split and
bound_of_live_six, are imported through RamseyLiveSix. The
alternative finite tests are independent of these results.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

/-- Only bounded hosts need the local test. Each induced subgraph
without a determining pair in every four-clique must allow one vertex
to be restored by lone spokes. -/
theorem bound_of_link_choices {V : Type*} [Fintype V] (G : SimpleGraph V) (h : Forces V 13)
    (step : Bounded G → ∀ U : Finset V, ¬ FourCliqueCondition (inside G U) →
      ∃ x ∈ U, ∃ I, LinkChoice (inside G U) x I) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  by_cases small : Bounded G
  · exact (HasReduction.of_induced (step small)).transfer fun H _ hk => free_of_forces13 H hk h
  unfold Bounded at small
  obtain ⟨v,high⟩ := not_forall.mp small
  refine ⟨univ \ neighborsIn G univ v,?_,transversal_of_neighborhood G v⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  omega

/-- These are exactly the two local Ramsey fields from the original Transfers. -/
structure RamseyData (V : Type*) : Prop where
  at28 : ∀ R : Finset V, R.card = 34 → RamseyOn R 28 8
  at41 : ∀ R : Finset V, R.card = 48 → RamseyOn R 41 10

variable {V : Type*} [Fintype V] {G F : SimpleGraph V}

theorem short_route_free (hk : G.CliqueFree 4) (bounded : Bounded G)
    (core : Core G F) (n : 63 ≤ Fintype.card V) (ram : RamseyData V)
    {R : Finset V} {k : ℕ} (route : Route G F R k) (small : R.card ≤ 49) :
    FreeIn G R k := by
  have a : ∀ U : Finset V, RamseyOn U 28 8 :=
    fun _ => ramsey_restrict (by omega : 34 ≤ Fintype.card V) (by decide) ram.at28
  have b : ∀ U : Finset V, RamseyOn U 41 10 :=
    fun _ => ramsey_restrict (by omega : 48 ≤ Fintype.card V) (by decide) ram.at41
  cases route with
  | active57 sz _ => omega
  | cut56 sz _ _ => omega
  | active49 sz active => exact active_fortynine hk a b core bounded sz active
  | protected48 sz x hx deg lone =>
    by_cases c : ColorableOn G R
    · obtain ⟨S,s,count,f⟩ := residual48 sz (b R) c hx deg lone
      exact ⟨S,s,count.ge,f⟩
    · exact uncolored_eleven hk a (by omega) c
  | star41 sz => exact free_ten hk a (b R) sz.ge
  | active35 sz active =>
    exact active_thirtyfive hk a core sz.ge active (fun x _ => bounded x)
  | protected34 sz x hx cap => exact protected_nine hk a sz.ge hx (by omega)

theorem short_plan_free (hk : G.CliqueFree 4) (bounded : Bounded G)
    (core : Core G F) (n : 63 ≤ Fintype.card V) (ram : RamseyData V)
    (plan : ShortPlan G F) : HasFree G 13 := by
  obtain ⟨A,R,k,l,b,r,s⟩ := plan
  obtain ⟨S,t,m,f⟩ := short_route_free hk bounded core n ram r s
  obtain ⟨ok,sz⟩ := glue G l t f
  exact ⟨A ∪ S,by omega,ok⟩

/-- No local classification assumptions remain at order 63. -/
theorem plan_sixtythree (hk : G.CliqueFree 4) (bounded : Bounded G)
    (core : Core G F) (n : Fintype.card V = 63) : ShortPlan G F :=
  by
    cases cut_plan core hk bounded with
    | pair u v z U e l hz f _ size =>
      obtain ⟨A,R,L,M,r,s⟩ := trim_pair core hk bounded e l (by omega) hz f
      exact ⟨A,R,11,L,M,r,by omega⟩
    | star A U a l _ size =>
      obtain ⟨S,s,t⟩ := exists_subset_card_eq (show 41 ≤ U.card by omega)
      exact ⟨A,S,10,l.trim s,by omega,Route.star41 t,by omega⟩

/-- A high core edge gives a protected 48-set even at order 64. -/
theorem plan_sixtyfour (hk : G.CliqueFree 4) (bounded : Bounded G)
    (core : Core G F) (n : 64 ≤ Fintype.card V) : ShortPlan G F := by
  obtain ⟨x,y,e,h⟩ := core.high hk bounded
  have a := bounded x
  have b := bounded y
  have d := h.trans (core.host_codegree x y)
  obtain ⟨A,R,l,m,r,s⟩ := plan_of_pair core hk bounded e (by unfold Affordable; omega)
  exact ⟨A,R,11,l,m,r,by omega⟩

/-- Of the two original Ramsey hypotheses, the larger one suffices. -/
theorem bound_from_41 (G : SimpleGraph V) (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V)
    (h : H13 V) (ram : ∀ R : Finset V, R.card = 48 → RamseyOn R 41 10) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  apply transversal_of_core_case G hk h
  intro F bd core
  have r41 : ∀ U : Finset V, RamseyOn U 41 10 :=
    fun _ => ramsey_restrict (by omega : 48 ≤ Fintype.card V) (by decide) ram
  exact finish_cut hk bd core (by decide : 41 ≤ 41) n r41

/-- Original two-field interface, retained for comparison. -/
theorem reduced_bound (G : SimpleGraph V) (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V)
    (h : H13 V) (ram : RamseyData V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_41 G hk n h ram.at41

theorem ramsey_data_of_cases (a : Cases28) (b : Cases41 28) : RamseyData V :=
  ⟨fun _ _ => ramsey_28_of_cases a _,fun _ _ =>
    ramsey_41_of_cases (ramsey_28_of_cases a) b _⟩

/-- Three finite extension tests with no use of the 28-vertex bound. -/
theorem bound_of_cases (G : SimpleGraph V) (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V)
    (h : H13 V) (tests : Cases41 30) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_41 G hk n h fun _ _ => ramsey_41_of_cases ramsey_eight_counting tests _

/-- Reduced tests with the certified residuals removed. -/
theorem bound_from_remaining (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (t : Remaining41) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_41 G hk n h fun _ _ => ramsey_41_reduced t _

/-- A single edge count at 34 vertices suffices for order 66. -/
theorem bound_66_sparse (G : SimpleGraph V) (hk : G.CliqueFree 4) (n : 66 ≤ Fintype.card V)
    (h : H13 V) (ban : NoSparse 34 117 117) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_of_core_case G hk h fun _ bd core =>
    finish_cut hk bd core (by decide : 41 ≤ 44) n (ramsey_44_sparse ban)

/-- For order 65 only the low end of the 34-vertex census is needed. -/
theorem bound_65_sparse (G : SimpleGraph V) (hk : G.CliqueFree 4) (n : 65 ≤ Fintype.card V)
    (h : H13 V) (ban : NoSparse 34 117 122) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_of_core_case G hk h fun _ bd core =>
    finish_cut hk bd core (by decide : 41 ≤ 43) n (ramsey_43_sparse ban)

end Erdos151
