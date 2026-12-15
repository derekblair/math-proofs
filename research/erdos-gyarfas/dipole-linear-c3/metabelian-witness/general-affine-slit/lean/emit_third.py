from pathlib import Path
exec(Path('emit_laurent.py').read_text().split("print('''import LaurentSupport")[0])
L=[d for g,d in ordered if g==3]
assert len(L)==4
base={(1,k):-1 for k in range(3)}
targets=[]
for d in L:
 R=Counter();s=0
 for (i,k),v in d:
  q,r=divmod(k,3);R[i,r]+=v;s+=q*v
 assert not s
 D=dict(difference(dict(R),base))
 possible={tuple(): 'c',difference(Dshift(0),{}):'c+(b-a)',difference(Dshift(2),{}):'c+T (T (b-a))',difference(Dshift(0)|Dshift(2),{}):'c+(b-a)+T (T (b-a))'}
 targets.append(possible[tuple(sorted(D.items()))])
print('''import LaurentSupport

set_option linter.unusedSimpArgs false
namespace OrderTwoSlit.General
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (a b : F)
''')
print('def thirdRhs : List F := ['+','.join(fmt(dict(d)) for d in L)+']')
print('''
theorem third_rhs_rectangle (δ : F) (hδ : T δ=δ)
    (ha : T (T (T a))-a=δ) (hb : T (T (T b))-b=δ) :
    thirdRhs T a b =
      let c := -(b+T b+T (T b))
      [TARGETS] := by
  have inv3 (z : F) (h : T (T (T z))-z=δ) :
      T.symm (T.symm (T.symm z))=z-δ := by
    apply T.injective
    apply T.injective
    apply T.injective
    simp only [AddEquiv.apply_symm_apply,map_sub,hδ]
    have h' : T (T (T z))=z+δ := by
      calc _ = (T (T (T z))-z)+z := by abel
           _ = _ := by rw [h,add_comm]
    rw [h']; abel
  simp only [thirdRhs,List.cons.injEq,inv3 a ha,inv3 b hb,and_true,map_sub]
  exact ⟨by abel,by abel,by abel,by abel⟩
'''.replace('TARGETS',','.join(targets)))
print('#print axioms third_rhs_rectangle\nend OrderTwoSlit.General')
