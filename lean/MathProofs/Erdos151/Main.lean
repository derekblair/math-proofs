import MathProofs.Erdos151.Square

/-!
The H = 13 reduction with the 56- and 57-vertex transfers removed.
The earlier conditional_bound and its original Inputs are in Reduction.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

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

/-- Three local consequences of the mixed-link classification still to derive. -/
structure LocalLinks (F : SimpleGraph V) : Prop where
  single : ∀ b, deficit F b < 0 → (marks F b 4).card = 1
  capacity : ∀ v, 0 < received F v → received F v < deficit F v
  coupling : (∀ v, deficit F v = 0) → PairingRule F

/-- Two remaining cases at order 63. -/
structure Cases63 (G F : SimpleGraph V) : Prop where
  cubic : (∀ ⦃x y⦄, F.Adj x y → codegree F x y = 3) → ShortPlan G F
  mixed : ¬ ShortPlan G F →
    (∃ x y, F.Adj x y ∧ codegree F x y = 4) → LocalLinks F

theorem plan_sixtythree (hk : G.CliqueFree 4) (bounded : Bounded G)
    (core : Core G F) (n : Fintype.card V = 63)
    (data : Cases63 G F) : ShortPlan G F := by
  by_contra no
  have cap {x y : V} (e : F.Adj x y) := remaining_codegrees core hk bounded n.ge no e
  by_cases low : ∀ ⦃x y⦄, F.Adj x y → codegree F x y ≤ 3
  · exact no (data.cubic fun _ _ e => cubic_of_cap core low e)
  push Not at low
  obtain ⟨x,y,e,large⟩ := low
  obtain ⟨_,le,upper,_⟩ := cap e
  have four : codegree F x y = 4 := by omega
  have lc := data.mixed no ⟨x,y,e,four⟩
  apply mixed_impossible F
  refine ⟨⟨x,y,(mem_marks F).mpr ⟨e,four⟩⟩,?_,core.mean,lc.single,lc.capacity,lc.coupling⟩
  intro u v uv
  obtain ⟨a,b,c,_⟩ := cap uv
  exact ⟨a,b.trans c⟩

/-- The only extra input at every order from 64 on is RamseyData. -/
theorem reduced_bound (G : SimpleGraph V) (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V)
    (h : H13 V) (ram : RamseyData V)
    (small : Fintype.card V = 63 → Bounded G → ∀ F, Core G F → Cases63 G F) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  apply transversal_bound
  by_cases bounded : Bounded G
  · by_cases c : ColorableOn G univ
    · exact colorable_case h.1 c
    obtain ⟨Q,core⟩ := select_core G c
    have done := short_plan_free hk bounded core n ram
    by_cases at63 : Fintype.card V = 63
    · exact done (plan_sixtythree hk bounded core at63 (small at63 bounded Q core))
    by_cases at64 : Fintype.card V = 64
    · by_cases plan : ShortPlan G Q
      · exact done plan
      exact square_free hk core bounded
        (fun _ => ramsey_restrict (by omega : 34 ≤ Fintype.card V) (by decide) ram.at28)
        (fun _ => ramsey_restrict (by omega : 48 ≤ Fintype.card V) (by decide) ram.at41)
        at64 plan
    obtain ⟨A,R,l,m,r,s⟩ := pair_later core hk bounded (by omega)
    exact done ⟨A,R,11,l,m,r,by omega⟩
  · unfold Bounded at bounded
    obtain ⟨b,hb⟩ := not_forall.mp bounded
    exact ⟨neighborsIn G univ b,by omega,neighborhood_free G hk univ b⟩

theorem from_sixtyfour (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 64 ≤ Fintype.card V) (h : H13 V) (ram : RamseyData V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  reduced_bound G hk (by omega) h ram fun small => False.elim (by omega)

end Erdos151
