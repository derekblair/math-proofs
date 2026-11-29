import BridgeRestrict

namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit

variable {F : Type} (A B V : Rev F)

theorem full_double_commuting_dyadic (x : F)
    (ha : ∀ y,A.run y ≠ y) (hb : ∀ y,B.run y ≠ y)
    (comm : ∀ y,B.run (A.run y)=A.run (B.run y))
    (commC : ∀ y,(conj B V).run (A.run y)=A.run ((conj B V).run y)) :
    FullCycle A B V 4 ∨ FullCycle A B V 8 ∨ FullCycle A B V 16 := by
  classical
  by_cases mov : ∃ y, ¬ railOrbit A y (V.run y)
  · obtain ⟨y,hy⟩ := mov
    exact full_moving_rail_dyadic A B V y ha hb comm commC hy
  have hv (y : F) : railOrbit A y (V.run y) := by
    by_contra h
    exact mov ⟨y,h⟩
  by_cases h4 : FullCycle A B V 4
  · exact Or.inl h4
  by_cases h8 : FullCycle A B V 8
  · exact Or.inr (Or.inl h8)
  by_cases h16 : FullCycle A B V 16
  · exact Or.inr (Or.inr h16)
  have hB := pointwise_of_no_short_dyadic A B (fun a b => Classical.propDecidable (a=b)) ha hb comm
    (fun h => h4 (first_inclusion h)) (fun h => h8 (first_inclusion h)) (fun h => h16 (first_inclusion h))
  let C := conj B V
  have hCi := pointwise_of_no_short_dyadic A.inv C.inv (fun a b => Classical.propDecidable (a=b))
    (inverse_fixed_free ha) (inverse_fixed_free (conj_fixed_free (V:=V) hb)) (invert_commute commC)
    (fun h => h4 (second_inclusion h)) (fun h => h8 (second_inclusion h)) (fun h => h16 (second_inclusion h))
  have hC := unflip_pointwise A C hCi
  obtain ⟨e,hE⟩ : ∃ e : Bool, B.run x=(signedRail A e).run x := by
    rcases hB x with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨f,hF⟩ : ∃ f : Bool, C.run (V.run x)=(signedRail A f).run (V.run x) := by
    rcases hC (V.run x) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have br (y : F) (hy : railOrbit A x y) : railOrbit A x (B.run y) :=
    orbit_run_of_sign A x B comm e hE y hy
  have bi (y : F) (hy : railOrbit A x y) : railOrbit A x (B.rev y) :=
    reverse_preserves_rail A B comm e hE hy
  have vr (y : F) (hy : railOrbit A x y) : railOrbit A x (V.run y) :=
    rail_trans A hy (hv y)
  have vi (y : F) (hy : railOrbit A x y) : railOrbit A x (V.rev y) :=
    orbit_rev_of_every_preserved A x V hv y hy
  let AA := railRestricted A x
  let BB := restrictRail A x B br bi
  let VV := restrictRail A x V vr vi
  let y0 := railBase A x
  have haa : AA.run y0≠y0 := fun he => ha x (congrArg Subtype.val he)
  have part : BB = signedRail AA e := normalize_sign_on_restricted_rail A x B comm e hE br bi
  have step (y : Rail A x) : VV.run (BB.run y)=(signedRail AA f).run (VV.run y) :=
    preserve_conj_on_restricted_rail A x B V commC f hF hv br bi vr vi y
  have lift (n : Nat) (h : FullCycle AA BB VV n) : FullCycle A B V n :=
    restrict_cycle_lift A x B V br bi vr vi h
  cases e
  · have p : BB=AA.inv := part
    have raw (y : Rail A x) :
        VV.run y = (signedRail AA f).run (VV.run (AA.run y)) := by
      have z := step (AA.run y)
      rw [p] at z
      change VV.run (AA.rev (AA.run y))=(signedRail AA f).run (VV.run (AA.run y)) at z
      rw [AA.left] at z
      exact z
    let WW := VV.mul AA
    have sign :
        (∀ y,WW.run (AA.run y)=AA.run (WW.run y)) ∨
        (∀ y,WW.run (AA.run y)=AA.rev (WW.run y)) := by
      cases f
      · left
        intro y
        change VV.run (AA.run (AA.run y)) = AA.run (VV.run (AA.run y))
        have h : VV.run (AA.run y)=AA.rev (VV.run (AA.run (AA.run y))) := raw (AA.run y)
        exact ((congrArg AA.run h).trans (AA.right _)).symm
      · right
        intro y
        change VV.run (AA.run (AA.run y)) = AA.rev (VV.run (AA.run y))
        have h : VV.run (AA.run y)=AA.run (VV.run (AA.run (AA.run y))) := raw (AA.run y)
        exact ((congrArg AA.rev h).trans (AA.left _)).symm
    have on : railOrbit AA y0 (WW.run y0) := restrict_rail_orbit A x (WW.run y0).property
    have toFull (n : Nat) (h : FullCycle AA AA WW n) : FullCycle A B V n := by
      apply lift n
      rw [p]
      exact gauge_inverse_mark AA VV h
    rcases same_normalized_orbit_dyadic AA WW y0 haa on sign with h|h|h
    · exact Or.inl (toFull 4 h)
    · exact Or.inr (Or.inl (toFull 8 h))
    · exact Or.inr (Or.inr (toFull 16 h))
  · have p : BB=AA := part
    have sign :
        (∀ y,VV.run (AA.run y)=AA.run (VV.run y)) ∨
        (∀ y,VV.run (AA.run y)=AA.rev (VV.run y)) := by
      cases f
      · right
        intro y
        simpa only [p,signedRail,if_false,Bool.false_eq_true] using step y
      · left
        intro y
        simpa only [p,signedRail,if_true] using step y
    have on : railOrbit AA y0 (VV.run y0) := restrict_rail_orbit A x (VV.run y0).property
    have toFull (n : Nat) (h : FullCycle AA AA VV n) : FullCycle A B V n := by
      apply lift n
      rwa [p]
    rcases same_normalized_orbit_dyadic AA VV y0 haa on sign with h|h|h
    · exact Or.inl (toFull 4 h)
    · exact Or.inr (Or.inl (toFull 8 h))
    · exact Or.inr (Or.inr (toFull 16 h))

#print axioms full_double_commuting_dyadic
end OrderTwoFullSlits
