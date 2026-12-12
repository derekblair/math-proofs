import LaurentLarge
import LaurentEqualActual
import LaurentSelect
import LaurentSplit

namespace OrderTwoSlit.General
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)

theorem dyadic_third_triple (a b : F) (anti : antiFree T)
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) (hplus : T (T (b-a)) ≠ -(b-a))
    (halfF : Function.Injective (fun z : F => z+z))
    (halfQ : Function.Injective (fun z : F ⧸ (differenceHom T).range => z+z))
    (w : F) (hn : gapExpr T 3 w ≠ 0)
    (small : ∀ x, gapExpr T 3 x=0 ∨ gapExpr T 3 x=gapExpr T 3 w ∨
         gapExpr T 3 x= -gapExpr T 3 w) :
    HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 32 := by
  classical
  by_cases r1 : qdiff T a=qdiff T b+qdiff T b
  · exact Or.inl (doubled_projection_right_c8 T a b halfQ pb r1)
  by_cases r2 : qdiff T b=qdiff T a+qdiff T a
  · exact Or.inl (doubled_projection_left_c8 T a b halfQ pa r2)
  right
  let P := qdiff T
  have hu := qdiff_nonzero_of_proper T a pa
  have hv := qdiff_nonzero_of_proper T b pb
  have nw : difference T w ≠ 0 := by
    intro e
    apply hn
    simp [gapExpr,sub_eq_zero.mp e]
  obtain ⟨starts,hinj⟩ := first_five_of_nonzero_third T anti w nw hn halfF
  let nrows := nearRows T P a b
  let frows := farRows T P a b
  have activeEq : activeLaurentRows T P a b=nrows++frows := active_split T P a b
  have make (x : F) (n : ∀ r∈nrows, gapExpr T r.1 x≠r.2)
      (f : ∀ r∈frows, gapExpr T r.1 x≠r.2) :
      HasCycle (affine T a) (affine T b) 32 := by
    apply w32_of_laurent_avoid T a b x anti pa pb hmove hplus
    intro r hr he
    have ha := collision_in_active T P a b (invariant_qdiff T) hu hv halfQ r1 r2 x r hr he
    rw [activeEq,List.mem_append] at ha
    exact ha.elim (fun h => n r h he) (fun h => f r h he)
  by_cases A : P a= -P b
  · have fnil : frows=[] := opposite_far_empty T P a b A hv r1
    have nlen : nrows.length < 5 := by
      have e := activeLaurent_bound T P a b hu hv halfQ r1
      simpa only [activeEq,fnil,List.append_nil] using e
    obtain ⟨i,hi⟩ := avoid_rows_with_key T (difference T) nrows nlen
      (fun row hr _ _ h => two_valued_gap_determines_first T anti (near_good_gap T P a b row hr) h)
      starts hinj
    exact make (starts i) hi (by simp [fnil])
  by_cases E : P a=P b ∧ P b+P b+P b=0
  · exact c32_equal_projected_third_triple T a b anti pa pb hmove hplus halfF halfQ E.1 E.2 w hn small
  have nlen : nrows.length < 2 := nonopposite_near_short T P a b hu A
  have flen : frows.length < 3 := by
    by_cases h3 : P b+P b+P b=0
    · exact unequal_far_short T P a b (fun e => E ⟨e,h3⟩) h3 halfQ
    · exact not_three_far_short T P a b h3
  obtain ⟨fs,fh⟩ := three_starts_third T w hn halfF
  obtain ⟨k,hk⟩ := avoid_rows_with_key T (gapExpr T 3) frows flen
    (fun row hr x y h => by simpa only [far_good_gap T P a b row hr] using h) fs fh
  obtain ⟨rep,hr,hm⟩ := two_first_in_any_third_fiber T w (fs k) small starts hinj
  obtain ⟨i,hi⟩ := avoid_rows_with_key T (difference T) nrows nlen
    (fun row hrow _ _ h => two_valued_gap_determines_first T anti (near_good_gap T P a b row hrow) h)
    rep hr
  apply make (rep i) hi
  intro row hrow h
  have g := far_good_gap T P a b row hrow
  rw [g,hm i] at h
  exact hk row hrow (by simpa only [g] using h)

#print axioms dyadic_third_triple
end OrderTwoSlit.General
