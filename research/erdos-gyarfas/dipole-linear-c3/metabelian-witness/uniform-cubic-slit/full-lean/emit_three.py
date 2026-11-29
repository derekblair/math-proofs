from itertools import combinations
W=['0101012102102102','0101210210210201','0121010102012012']
def trace(w,h):
 S=[(0,0,0,0)]
 for c in map(int,w):
  s,r,m,n=S[-1]
  if c==1:
   u,v=(1,0) if not r else (-1,h)
   if not s:m,n=m+u,n+m+v
   else:m,n=m-u,n-v-(m-u)
  if c==2:
   assert(s,r) in [(0,0),(1,1)]
   r^=1
  S.append((s^1,r,m,n))
 return S
def fmt(m,n):return f'({m} : ℤ) • a + ({n} : ℤ) • e'
print('''import CubicRatioActual
import CubicProjectionArithmetic
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace OrderTwoSlit
open OrderTwoRecover
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a e : F)
variable (ha : T a = a+e) (he : T e = e)
variable (pe : P e = 0) (o3 : (3 : ℤ) • e = 0) (en : e ≠ 0)
variable (sep : ∀ k : ℤ, 0 < |k| → |k| ≤ 3 → k • P a ≠ 0)
''')
for h,w in enumerate(W):
 S=trace(w,h)
 assert S[-1][:3]==S[0][:3] and S[-1][3]%3==0,(h,S[-1])
 def nd(i):return f'{["L","R"][S[i][0]]} {str(bool(S[i][1])).lower()} v{i}'
 print(f'''include ha he pe o3 en sep in
theorem opposite_three_tape_{h} : HasCycle (affine T a) (affine T (-a + ({h} : ℤ) • e)) 16 := by''')
 for i,(_,_,m,n) in enumerate(S):print(f'  let v{i} : F := {fmt(m,n)}')
 print(f'  have vret : v16 = v0 := by simp only [v16,v0,zero_zsmul,zero_add] <;> rw [mod_three_smul e o3 ({S[-1][3]})] <;> change (0 : ℤ) • e = 0 <;> simp')
 for i,c in enumerate(map(int,w)):
  s,r,_,_=S[i];j=i+1
  print(f'  have e{i} : Edge (affine T a) (affine T (-a + ({h} : ℤ) • e)) ({nd(i)}) ({nd(j)}) := by')
  if c in (0,2):
   print(f'    have eq : v{j}=v{i} := rfl')
   pr=f'Edge.{"cross0" if c==2 else "idEdge _"} v{i}'
   print(f'    rw [eq]\n    exact {"Edge.inv ("+pr+")" if s else pr}')
  else:
   l,t=(i,j) if s==0 else (j,i);g='a' if not r else f'(-a + ({h} : ℤ) • e)'
   print(f'    have eq : T v{l}+{g}=v{t} := by simp only [v{l},v{t},map_zero,map_add,map_zsmul,ha,he,zero_zsmul,zero_add,add_zero] <;> abel')
   pr=f'Edge.marked{r} v{l}'
   print(f'    rw [← eq]\n    exact {"Edge.inv ("+pr+")" if s else pr}')
 ps=[]
 for i,j in combinations(range(16),2):
  if S[i][:2]!=S[j][:2]:continue
  ps.append(f'd{i}_{j}')
  p,q=S[i][2]-S[j][2],S[i][3]-S[j][3]
  print(f'  have d{i}_{j} : v{i} ≠ v{j} := by\n    intro eq')
  if p:
   assert abs(p)<=3
   print(f'    apply sep ({p}) (by decide) (by decide)')
   print(f'    calc\n      _ = P v{i}-P v{j} := by simp only [v{i},v{j},map_zero,map_add,map_zsmul,pe,zsmul_zero,add_zero,zero_zsmul,zero_add] <;> abel\n      _ = 0 := sub_eq_zero.mpr (congrArg P eq)')
  else:
   assert q%3
   print(f'    apply nonzero_residue_smul o3 en (i:=({q})) (by decide)')
   print(f'    calc\n      _ = v{i}-v{j} := by simp only [v{i},v{j},zero_zsmul,zero_add,add_zero] <;> abel\n      _ = 0 := sub_eq_zero.mpr eq')
 print(f'  refine ⟨{nd(0)},[{",".join(map(nd,range(1,16)))}],rfl,?_,?_⟩')
 print('  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,'+','.join(ps)+']')
 print(f'  · have ef : Edge (affine T a) (affine T (-a + ({h} : ℤ) • e)) ({nd(15)}) ({nd(0)}) := by rw [← vret]; exact e15')
 print('    exact '+''.join(f'.step e{i} (' for i in range(15))+'.edge ef'+')'*15)
 print(f'#print axioms opposite_three_tape_{h}\n')
print('end OrderTwoSlit')
