src=open('CubicNonzeroActual.lean').read()
src=src[src.index('theorem nonzero_norm_b_dyadic_eight_image'):src.index('#print axioms quotient_difference')]
src=src.replace('nonzero_norm_b_dyadic_eight_image','nonzero_norm_b_dyadic_five_image').replace('Fin 8','Fin 5')
src=src.replace('HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 32','HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 32')
src=src.replace('    let P := QuotientAddGroup.mk\' J','    let P := qdiff T')
a=src.index('  by_cases hn :'); b=src.index('    let J',a)
src=src[:a]+'''  by_cases r1 : qdiff T a = qdiff T b + qdiff T b
  · exact Or.inr (Or.inl (doubled_projection_right_c8 T a b hc half pb r1))
  by_cases r2 : qdiff T b = qdiff T a + qdiff T a
  · exact Or.inr (Or.inl (doubled_projection_left_c8 T a b hc half pa r2))
  by_cases hn : HasCycle (affine T a) (affine T b) 4
  · exact Or.inl hn
  · right; right
'''+src[b:]
src=src.replace('avoid_active_targets T (P a) (P b)','avoid_active_targets_five T (P a) (P b)').replace('(hnpj a pa) (quotient_difference_no_two T half) hc start hstart','(hnpj a pa) r1 r2 hc start hstart')
top=open('CubicLargeActual.lean').read()
top=top[top.index('theorem cubic_dyadic_eight_image'):top.index('#print axioms cubic_dyadic_eight_image')]
top=top.replace('eight_image','five_image').replace('Fin 8','Fin 5')
top=top.replace('HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 32','HasCycle (affine T a) (affine T b) 4 ∨ HasCycle (affine T a) (affine T b) 8 ∨ HasCycle (affine T a) (affine T b) 32')
top=top.replace('    · right\n','    · right; right\n')
a=top.index('      let cut'); b=top.index('    · have h3',a)
top=top[:a]+'''      exact zero_norm_c32_five_image T a b hc (h0 a ha) (h0 b hb) pa pb hne half.1 start hstart
'''+top[b:]
top=top.replace('start his with h | h','start his with h | h | h').replace('      · exact Or.inr (mirror_affine_cycle T a b h)','      · exact Or.inr (Or.inl (mirror_affine_cycle T a b h))\n      · exact Or.inr (Or.inr (mirror_affine_cycle T a b h))')
top=top.replace('start hstart with h | h','start hstart with h | h | h').replace('  · exact ⟨32','  · exact ⟨8,Or.inr (Or.inl rfl),h⟩\n  · exact ⟨32')
print('''import CubicRatioActual
import CubicBudgetFive
import CubicLargeActual

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)
''')
print(src)
print(top)
print('''#print axioms nonzero_norm_b_dyadic_five_image
#print axioms cubic_dyadic_five_image
#print axioms origin_dyadic_five_image
end OrderTwoSlit''')
