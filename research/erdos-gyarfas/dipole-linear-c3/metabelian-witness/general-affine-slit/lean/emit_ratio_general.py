from collections import Counter
from itertools import combinations
def trace(W):
 S=[(0,0,0,Counter())]
 for c in map(int,W):
  s,r,e,P=S[-1]
  if c==1:
   k=1-2*s;e+=k
   P=Counter({(i,j+k):v for (i,j),v in P.items()})
   P[r,0 if k==1 else -1]+=k
  if c==2:r^=1
  S.append((s^1,r,e,P))
 return S
def app(k,x):
 for _ in range(abs(k)): x=f'{"T" if k>0 else "T.symm"} ({x})'
 return x
def fmt(P):
 return ' + '.join(f'({v} : ℤ) • ({app(k,"ab"[i])})' for (i,k),v in sorted(P.items()) if v) or '0'
def emit(W,K):
 S=trace(W)
 def nd(i):return f'{["L","R"][S[i][0]]} {str(bool(S[i][1])).lower()} v{i}'
 z='a' if K==1 else 'b'; other='b' if K==1 else 'a'; k=K
 print(f'''theorem ratio_{K}_tape (x : F) (hret : {app(S[-1][2],'x')} + ({fmt(S[-1][3])}) = x)
    (he : P {other}=P {z}+P {z}) (hn : P {z} ≠ 0) (hn2 : P {z}+P {z} ≠ 0) :
    HasCycle (affine T a) (affine T b) 8 := by
  have hPi (z : F) : P (T.symm z)=P z := (hP (T.symm z)).symm.trans (congrArg P (T.apply_symm_apply z))''')
 for i,(s,r,e,C) in enumerate(S): print(f'  let v{i} : F := {app(e,"x")} + ({fmt(C)})')
 for i,c in enumerate(map(int,W)):
  s,r,_,_=S[i];j=i+1
  print(f'  have e{i} : Edge (affine T a) (affine T b) ({nd(i)}) ({nd(j)}) := by')
  if c in (0,2):
   print(f'    have h : v{j}=v{i} := rfl')
   pr=f'Edge.{"cross0" if c==2 else "idEdge _"} v{i}'
   print(f'    rw [h]\n    exact {"Edge.inv ("+pr+")" if s else pr}')
  else:
   l,h=(i,j) if s==0 else (j,i);z0='ab'[r]
   print(f'    have h : T v{l}+{z0}=v{h} := by simp only [v{l},v{h},map_add,map_neg,map_zsmul,map_zero,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply] <;> abel')
   pr=f'Edge.marked{r} v{l}'
   print(f'    rw [← h]\n    exact {"Edge.inv ("+pr+")" if s else pr}')
 ps=[]
 for i,j in combinations(range(8),2):
  if S[i][:2]!=S[j][:2]:continue
  ps.append(f'd{i}_{j}')
  def ev(C):return sum(v*(1 if k==K-1 else 2) for (k,_),v in C.items())
  d=ev(S[i][3])-ev(S[j][3]);assert abs(d) in (1,2)
  lhs=f'P {z}' if abs(d)==1 else f'P {z}+P {z}'
  a,b=(i,j) if d>0 else (j,i)
  print(f'  have d{i}_{j} : v{i} ≠ v{j} := by\n    intro e\n    apply {"hn" if abs(d)==1 else "hn2"}')
  print(f'    calc\n      {lhs} = P v{a}-P v{b} := by simp only [v{i},v{j},map_add,map_zsmul,map_zero,hP,hPi,he] <;> abel\n      _ = 0 := sub_eq_zero.mpr (congrArg P {"e" if d>0 else "e.symm"})')
 print(f'  refine ⟨{nd(0)},[{",".join(map(nd,range(1,8)))}],rfl,?_,?_⟩')
 print('  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,'+','.join(ps)+']')
 print(f'  · have h0 : v8=v0 := by simpa only [v8,v0,add_zero] using hret\n    have ef : Edge (affine T a) (affine T b) ({nd(7)}) ({nd(0)}) := by rw [← h0]; exact e7\n    exact '+''.join(f'.step e{i} (' for i in range(7))+'.edge ef'+')'*7)
 print('')
print('''import LaurentSupport
set_option linter.unusedSimpArgs false
namespace OrderTwoSlit.General
open OrderTwoRecover
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a b : F)
variable (hP : ∀ z, P (T z) = P z)
include hP in''')
emit('01012012',1)
print('include hP in')
emit('01201012',2)
print('#print axioms ratio_1_tape\n#print axioms ratio_2_tape\nend OrderTwoSlit.General')
