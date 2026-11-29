from pathlib import Path
def select(name,start,end):
 s=Path(name+'.lean').read_text()
 return s[s.index(start):s.index(end,s.index(start))]
parts=[
 select('CubicOrigin','theorem restrict_origin_cycle','#print axioms'),
 select('CubicRatioActual','theorem doubled_projection_left_c8','#print axioms'),
 select('CubicFiveActual','theorem nonzero_norm_b_dyadic_five_image','theorem origin_dyadic_five_image'),
 select('CubicNonopposite','theorem nonzero_norm_b_dyadic_nonopposite','#print axioms'),
 select('CubicThreeOpposite','theorem opposite_three_image_cycle','#print axioms'),
 select('CubicThreeActual','private theorem three_with_right_norm','#print axioms'),
 select('CubicSlitFinal','theorem cubic_dyadic_any_image','#print axioms')
]
body='\n'.join(parts).replace('Function.Bijective','Function.Injective').replace('half.1','half')
body=body.replace('quotient_difference_no_two T half','cubic_quotient_difference_no_two T hc half')
body=body.replace('(fixed_halving T half)','(fun _ _ e => Subtype.ext (half (congrArg Subtype.val e)))')
print('''import CubicSlitFinal
import CubicInjectiveQuotient

namespace OrderTwoSlit.NoTwoTorsion
open OrderTwoRecover
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F)
''')
print(body)
print('''#print axioms cubic_dyadic_any_image
#print axioms origin_dyadic_any_image
end OrderTwoSlit.NoTwoTorsion''')
