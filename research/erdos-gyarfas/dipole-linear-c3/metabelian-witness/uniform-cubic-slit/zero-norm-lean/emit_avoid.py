from collections import Counter
from itertools import combinations
W='01012012012012102012102102102012'
S=[(0,0,0,Counter())]
for c in map(int,W):
 s,r,e,P=S[-1]
 if c==1:
  d=1-2*s;e=(e+d)%3
  P=Counter({(i,(j+d)%3):v for (i,j),v in P.items()})
  P[r,0 if d==1 else 2]+=d
 if c==2:
  assert (s,r) in ((0,0),(1,1))
  r^=1
 S.append((s^1,r,e,P))
def norm(P):
 return [P[i,j]-P[i,2] for i in range(2) for j in range(2)]
def fmt(P):
 lst=['a','T a','b','T b']
 return ' + '.join((f'({n} : ℤ) • ({v})') for n,v in zip(norm(P),lst) if n) or '0'
def tx(e):return ['x','T x','T (T x)'][e]
pure={}
mixed={}
for i,j in combinations(range(32),2):
 s,r,e,P=S[i];s1,r1,e1,Q=S[j]
 if (s,r)!=(s1,r1):continue
 if e==e1:pure[i,j]=norm(P-Q) # Counter - drops negatives: reset below
 else:mixed[i,j]=tuple((sum(Q[t,k]-P[t,k] for k in range(3)))%3 for t in range(2))
print('mixed residue ledger',sorted(set(mixed.values())),len(mixed))
assert all((i+j)%3!=0 for i,j in mixed.values())
targets={}
on={}
for i,j in mixed:
 l,r=i,j
 if (S[r][2]-S[l][2])%3!=1:l,r=r,l
 p,q=S[l],S[r]
 D=Counter({(h,(k-p[2])%3):v for (h,k),v in p[3].items()})
 D.subtract({(h,(k-p[2])%3):v for (h,k),v in q[3].items()})
 u,v=[sum(norm(D)[2*t:2*t+2]) for t in range(2)]
 if (u-v)%3==0:
  key=tuple(norm(D));targets.setdefault(key,(len(targets),D))
  on[i,j]=(l,r,p[2],targets[key][0])
assert len(targets)==4
head='''import CubicDifference
set_option linter.unusedSimpArgs false

namespace OrderTwoSlit
open OrderTwoRecover

variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a b x : F)
variable (hc : ∀ z, cub T z = z)
variable (ha : T (T a) = -(a + T a)) (hb : T (T b) = -(b + T b))
variable (hP : ∀ z, P (T z) = P z)
variable (hne : T (b-a) ≠ b-a)
variable (hhalf : Function.Injective (fun z : F => z+z))

include x hc ha hb hP hne hhalf in
set_option maxHeartbeats 0 in
theorem zero_norm_c32_avoiding_four
    (hsep : ∀ i j : ℤ, ((i%3=0 ∧ j%3≠0) ∨ (i%3≠0 ∧ j%3=0)) → i • P a + j • P b ≠ 0)
    (avoid : ∀ j : Fin 4, difference T x ≠ [TARGETS][j]) :
    HasCycle (affine T a) (affine T b) 32 := by
  have h3 (z : F) : T (T (T z)) = z := hc z
  have hTI (z : F) : T.symm z = T (T z) := by
    apply T.injective
    rw [T.apply_symm_apply, h3]
  have hd : b-a ≠ 0 := by
    intro h
    apply hne
    rw [h,map_zero]
  have hdd : (b-a)+(b-a) ≠ 0 := by
    intro h
    exact hd (hhalf (by simpa using h))
'''
def var(i):return f'v{i}'
with open('CubicZeroNormAvoid.lean','w') as f:
 w=lambda s:f.write(s+'\n')
 w(head.replace("TARGETS",",".join("("+fmt(D)+")" for _,D in targets.values())))
 for i, (s,r,e,P) in enumerate(S):
  w(f'  let v{i} : F := {tx(e)} + ({fmt(P)})')
 w('  have hret : v32 = v0 := by rfl')
 for i,c in enumerate(map(int,W)):
  s,r,_,_=S[i]
  j=i+1
  u=f'{["L","R"][s]} {str(bool(r)).lower()} (v{i})'
  v=f'{["L","R"][S[j][0]]} {str(bool(S[j][1])).lower()} (v{j})'
  w(f'  have e{i} : Edge (affine T a) (affine T b) ({u}) ({v}) := by')
  if c in (0,2):
   w(f'    have h : v{j} = v{i} := by rfl')
   nam='cross0' if c==2 else 'idEdge _'
   arg=f'v{i}'
   proof=f'Edge.{nam} {arg}'
   w(f"    rw [h]\n    exact {'Edge.inv ('+proof+')' if s else proof}")
  else:
   k,l=(i,j) if s==0 else (j,i)
   c0='ab'[r]
   w(f'    have h : T v{k} + {c0} = v{l} := by')
   w(f'      simp only [v{k},v{l},map_add,map_neg,map_zsmul,map_zero,h3]; simp (config := {{ failIfUnchanged := false }}) only [ha,hb]; abel')
   pr=f'Edge.marked{r} (v{k})'
   w(f"    nth_rw {1 if s else 2} [← h]" if False else f"    rw [← h]\n    exact {'Edge.inv ('+pr+')' if s else pr}")
 for i,j in [*pure,*mixed]:
  w(f'  have h_{i}_{j} : v{i} ≠ v{j} := by')
  w('    intro he')
  if (i,j) in on:
   l,r,power,k=on[i,j]
   D=list(targets.values())[k][1]
   w(f'    apply avoid ⟨{k},by decide⟩')
   w(f'    change difference T x = {fmt(D)}')
   he='he' if l==i else 'he.symm'
   see=['id','(fun z => T (T z))','T'][power]
   w(f'    have h := congrArg {see} (sub_eq_zero.mpr {he})')
   w(f'    simp only [id,v{l},v{r},map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h')
   w('    simp only [ha,hb] at h')
   w(f'    have hh : {fmt(D)} - difference T x = 0 := by')
   w('      simp only [difference]; convert h using 1 <;> abel')
   w('    exact (sub_eq_zero.mp hh).symm')
  elif (i,j) in mixed:
   PP=S[i][3]; QQ=S[j][3]
   ii,jj=(sum(norm(PP)[2*t+k]-norm(QQ)[2*t+k] for k in range(2)) for t in range(2))
   w(f'    apply hsep ({ii}) ({jj}) (by decide)')
   w(f'    have h := congrArg P he\n    simp only [v{i},v{j},map_add,map_zsmul,hP] at h')
   w(f'    calc\n      _ = P v{i} - P v{j} := by simp only [v{i},v{j},map_add,map_zsmul,map_zero,zero_zsmul,hP]; abel\n      _ = 0 := sub_eq_zero.mpr (congrArg P he)')
  else:
   PP=S[i][3]; QQ=S[j][3]
   D=[p-q for p,q in zip(norm(PP),norm(QQ))]
   # target from d, doubled d, or T d-d and cyclic shifts; reduce norms
   d=Counter({(0,0):-1,(1,0):1})
   done=False
   for kind in range(3):
    for power in range(3):
     z=Counter({(i,(j+power)%3):v for (i,j),v in d.items()})
     if kind==1:z=Counter({k:2*v for k,v in z.items()})
     if kind==2:
      zz=Counter({(i,(j+1)%3):v for (i,j),v in z.items()});zz.subtract(z);z=zz
     for sign in (1,-1):
      if D==[sign*u for u in norm(z)]:
       arg=['b-a','(b-a)+(b-a)','T (b-a)-(b-a)'][kind]
       fn=['id','T','(fun y => T (T y))'][power]
       nonz=['hd','hdd','sub_ne_zero.mpr hne'][kind]
       w(f'    have h0 : {fn} ({arg}) = 0 := by')
       vals=(i,j) if sign==1 else (j,i)
       w(f'      calc\n        _ = v{vals[0]} - v{vals[1]} := by simp only [id,v{i},v{j},map_add,map_sub,h3]; simp (config := {{ failIfUnchanged := false }}) only [ha,hb]; abel\n        _ = 0 := sub_eq_zero.mpr {"he" if sign==1 else "he.symm"}')
       w(f'    exact ({nonz}) ({["h0","T.injective (by simpa using h0)","T.injective (T.injective (by simpa using h0))"][power]})')
       done=True
   assert done,(i,j,D)
 def node(i):
  s,r,_,_=S[i];return f'{["L","R"][s]} {str(bool(r)).lower()} v{i}'
 w(f'  refine ⟨{node(0)},[{",".join(map(node,range(1,32)))}],rfl,?_,?_⟩')

 hs=[f'h_{i}_{j}' for i,j in [*pure,*mixed]]
 w('  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,'+','.join(hs)+',not_false_eq_true,and_true,true_and]')
 w('  · rw [← hret]')
 w('    exact '+''.join(f'.step e{i} (' for i in range(31))+'.edge e31'+')'*31)
 w('#print axioms zero_norm_c32_avoiding_four\nend OrderTwoSlit')
