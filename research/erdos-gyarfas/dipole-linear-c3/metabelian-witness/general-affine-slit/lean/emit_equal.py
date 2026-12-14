exec(open('emit_laurent.py').read().split("print('''import LaurentSupport")[0])
print('''import LaurentFilter
import LaurentThirdEquations
import LaurentRectangle
import LaurentThirdImage

namespace OrderTwoSlit.General
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a b : F)

theorem active_equal_three (eq : P a=P b) (o3 : P b+P b+P b=0)
    (pb : P b ≠ 0) (half : Function.Injective (fun x : Q => x+x))
    (r : Nat × F) (hr : r ∈ activeLaurentRows T P a b) :
    r.1=3 ∧ r.2 ∈ thirdRhs T a b := by
  classical
  have n2 : P b+P b≠0 := fun h => pb (half (by simpa using h))
  have A : P a≠ -P b := by
    intro e
    rw [eq] at e
    exact n2 ((congrArg (·+P b) e).trans (neg_add_cancel _))
  have B : P a+P a≠P b+P b+P b := by simpa only [eq,o3] using n2
  have C : P a≠P b+P b+P b := by simpa only [eq,o3] using pb
  have D : P a= -(P b+P b) := eq.trans (eq_neg_of_add_eq_zero_right o3)
  have E : P b= -(P a+P a) := by rw [eq]; exact eq_neg_of_add_eq_zero_right o3
  simp only [activeLaurentRows,weightedRows,if_neg A,if_neg B,if_neg C,if_pos D,if_pos E,if_pos o3,
    List.nil_append,List.mem_append] at hr
  rcases hr with (h | h) | h
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    rw [← hi]
    fin_cases i <;> exact ⟨rfl,by simp [thirdRhs]⟩
  · rw [List.mem_singleton.mp h]
    exact ⟨rfl,by simp [thirdRhs]⟩
  · rw [List.mem_singleton.mp h]
    exact ⟨rfl,by simp [thirdRhs]⟩

theorem c32_equal_projected_third_triple
    (anti : antiFree T)
    (ha : ∀ y, difference T y ≠ a) (hb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) (hplus : T (T (b-a)) ≠ -(b-a))
    (halfF : Function.Injective (fun z : F => z+z))
    (halfQ : Function.Injective (fun z : F ⧸ (differenceHom T).range => z+z))
    (eq : qdiff T a=qdiff T b) (o3 : qdiff T b+qdiff T b+qdiff T b=0)
    (w : F) (hn : gapExpr T 3 w ≠ 0)
    (small : ∀ x, gapExpr T 3 x=0 ∨ gapExpr T 3 x=gapExpr T 3 w ∨
         gapExpr T 3 x= -gapExpr T 3 w) :
    HasCycle (affine T a) (affine T b) 32 := by
  let j := gapExpr T 3 w
  let K := (thirdHom T).range
  let Q0 := QuotientAddGroup.mk' K
  have jmem : j ∈ K := ⟨w,rfl⟩
  have hfix (y : F) (hy : y∈K) : T y=y := third_image_triple_fixed T anti w hn small y hy
  have hneq : j ≠ -j := by
    intro e
    apply hn
    apply halfF
    change j+j=0+0
    calc
      _ = j+(-j) := congrArg (j+·) e
      _ = _ := by simp
  have e0 : qdiff T (b-a)=0 := by simp only [map_sub,eq,sub_self]
  obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_zero_iff (b-a)).mp e0
  change difference T z=b-a at hz
  have hm0 : gapExpr T 3 (b-a)=0 := by
    rw [← hz,third_on_first]
    exact sub_eq_zero.mpr (hfix _ ⟨z,rfl⟩)
  have common : gapExpr T 3 b=gapExpr T 3 a := by
    change thirdHom T (b-a)=0 at hm0
    rw [map_sub] at hm0
    exact sub_eq_zero.mp hm0
  have rect := third_rhs_rectangle T a b (gapExpr T 3 a) (hfix _ ⟨a,rfl⟩) rfl common
  have hd0 : Q0 (b-a) ≠ 0 := fun h => hmove (hfix _ ((QuotientAddGroup.eq_zero_iff _).mp h))
  have he0 : Q0 (T (T (b-a))) ≠ 0 := by
    intro h
    exact hmove (T.injective (T.injective (hfix _ ((QuotientAddGroup.eq_zero_iff _).mp h))))
  have j0 : Q0 j=0 := (QuotientAddGroup.eq_zero_iff _).mpr jmem
  have jneg : Q0 (-j)=Q0 (0 : F) := by simp only [map_neg,j0,neg_zero,map_zero]
  have jpos : Q0 j=Q0 (0 : F) := by simpa only [map_zero] using j0
  obtain ⟨p,hpj,hp⟩ := avoid_parallelogram_in_coset Q0 (-(b+T b+T (T b))) (b-a)
    (T (T (b-a))) 0 j (-j) hd0 he0 (Ne.symm hn) (by simpa using hn) hneq jpos jneg
  have pre : ∃ x, gapExpr T 3 x=p := by
    rcases hpj with rfl | rfl | rfl
    · exact ⟨0,by simp [gapExpr]⟩
    · exact ⟨w,rfl⟩
    · exact ⟨-w,by change thirdHom T (-w)= -j; rw [map_neg]; rfl⟩
  obtain ⟨x,hx⟩ := pre
  have pbn := qdiff_nonzero_of_proper T b hb
  have pan := qdiff_nonzero_of_proper T a ha
  have r1 : qdiff T a ≠ qdiff T b+qdiff T b := by
    intro h; rw [eq] at h
    exact pbn (add_left_cancel (h.symm.trans (add_zero _).symm))
  have r2 : qdiff T b ≠ qdiff T a+qdiff T a := by
    intro h
    exact r1 (eq.trans (by simpa only [eq] using h))
  apply w32_of_laurent_avoid T a b x anti ha hb hmove hplus
  intro r hr he
  obtain ⟨rg,rm⟩ := active_equal_three T (qdiff T) a b eq o3 pbn halfQ r
    (collision_in_active T (qdiff T) a b (invariant_qdiff T) pan pbn halfQ r1 r2 x r hr he)
  rw [rg,hx] at he
  apply hp
  rw [rect] at rm
  rw [he]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rm ⊢
  tauto

#print axioms active_equal_three
#print axioms c32_equal_projected_third_triple
end OrderTwoSlit.General''')
