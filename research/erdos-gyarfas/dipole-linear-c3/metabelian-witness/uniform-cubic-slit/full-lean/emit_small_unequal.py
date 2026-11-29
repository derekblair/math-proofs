s=open('CubicFiveActual.lean').read()
s=s[s.index('theorem nonzero_norm_b_dyadic_five_image'):s.index('theorem cubic_dyadic_five_image')]
s=s.replace('nonzero_norm_b_dyadic_five_image','nonzero_norm_b_dyadic_nonopposite')
s=s.replace('    (start : Fin 5 → F) (hstart : Function.Injective (fun i => difference T (start i)))','    (ho : qdiff T a ≠ -qdiff T b)')
s=s.replace('obtain ⟨i,hi⟩ := avoid_active_targets_five','obtain ⟨x,hi⟩ := avoid_active_targets_two')
s=s.replace('r1 r2 hc start hstart','r1 r2 ho hc (b-a) (sub_ne_zero.mpr hne)')
s=s.replace('T P a b (start i)','T P a b x')
print('''import CubicFiveActual
import CubicBudgetTwo

namespace OrderTwoSlit
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)
'''+s+'''#print axioms nonzero_norm_b_dyadic_nonopposite
end OrderTwoSlit
''')
