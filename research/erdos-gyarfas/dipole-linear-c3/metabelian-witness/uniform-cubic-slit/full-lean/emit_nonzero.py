from collections import Counter, defaultdict
from itertools import combinations
W='20101012012101021020121021010201'
S=[(0,0,0,Counter())]
for c in map(int,W):
 s,r,e,P=S[-1]
 if c==1:
  d=1-2*s;e+=d
  P=Counter({(i,(j+d)%3):v for (i,j),v in P.items()})
  P[r,0 if d==1 else 2]+=d
 if c==2:
  assert (s,r) in ((0,0),(1,1));r^=1
 S.append((s^1,r,e,P))
def rot(P,k):return Counter({(i,(j+k)%3):v for (i,j),v in P.items()})
def sub(P,Q):return Counter({key:P[key]-Q[key] for key in P.keys()|Q.keys() if P[key]-Q[key]})
def plus(P,Q):return sub(P,Counter({key:-q for key,q in Q.items()}))
def scale(P,s):return Counter({k:s*v for k,v in P.items() if v})
def sig(P):return tuple(P[i,j] for i in range(2) for j in range(3))
def fmt(P):
 return ' + '.join(f'({n} : ℤ) • ({v})' for n,v in zip(sig(P),
  ['a','T a','T (T a)','b','T b','T (T b)']) if n) or '0'
def app(k,s):return ['('+s+')','T ('+s+')','T (T ('+s+'))'][k%3]
def tx(e):return ['x','T x','T (T x)'][e%3]
def aug(P):return tuple(sum(P[i,j] for j in range(3)) for i in range(2))
d=Counter({(0,0):-1,(1,0):1})
pure,pureN,mono,mixed,nn={},{},{},{},{}
groups=[[],[],[],[],[]]
forms=[(1,-2),(1,1),(-2,1),(2,-3),(-1,3)]
for i,j in combinations(range(32),2):
 p,q=S[i],S[j]
 if p[:2]!=q[:2]:continue
 r=abs(q[2]-p[2])
 if '2' not in W[i:j] and r in (1,2):
  mono[i,j]=r
  continue
 diff=sub(p[3],q[3])
 if r==0:
  for k in range(3):
   for u in [-1,0,1]:
    for sg in [1,-1]:
     a=scale(plus(rot(d,k),scale(rot(d,k+2),u)),sg)
     if sig(a)==sig(diff):pure[i,j]=(k,u,sg)
  assert (i,j) in pure,(i,j,diff)
 elif r==3:
  for k in range(3):
   for sg in [1,-1]:
    a=scale(rot(d,k),sg)
    if sig(sub(rot(diff,1),diff))==sig(sub(rot(a,1),a)):pureN[i,j]=(k,sg)
  if (i,j) not in pureN:
   assert sig(diff) in ((0,0,0,-1,-1,-1),(0,0,0,1,1,1)),((i,j),diff)
   nn[i,j]=sig(diff)[-1]
 else:
  l,h=(i,j) if (q[2]-p[2])%3==1 else (j,i)
  D=rot(sub(S[l][3],S[h][3]),-S[l][2])
  g=aug(D)
  if g in forms:
   k=forms.index(g)
   if sig(D) not in list(map(sig,groups[k])):groups[k].append(D)
   n=list(map(sig,groups[k])).index(sig(D))
  else:
   assert sum(x!=0 for x in g)==1 and max(map(abs,g))<=2
   k=n=None
  mixed[i,j]=(l,h,D,g,k,n)
assert [len(g) for g in groups]==[3,3,1,1,1]
print('nonzero tape counts:',[len(k) for k in (pure,pureN,nn,mono,mixed)])
def selector(k):
 g=groups[k]
 return '['+','.join('('+fmt(v)+')' for v in g)+'][j]' if len(g)>1 else fmt(g[0])
def group(k):return ('(fun j : Fin 3 => '+selector(k)+')') if k<2 else '('+selector(k)+')'
header='''import CubicNonzeroCount
import CubicMonochrome

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace OrderTwoSlit
open OrderTwoRecover
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a b x : F)
variable (hc : ∀ z, cub T z = z)
variable (hP : ∀ z, P (T z) = P z)
variable (hne : T (b-a) ≠ b-a)
variable (hhalf : Function.Injective (fun z : F => z+z))

include x hc hP hne hhalf in
set_option maxHeartbeats 0 in
theorem nonzero_norm_c32_generic
    (nb : b + T b + T (T b) ≠ 0)
    (hpa : P a ≠ 0) (hpb : P b ≠ 0)
    (halfQ : Function.Injective (fun z : Q => z+z))
    (hfa : ∀ z, (affine T a).run z ≠ z)
    (hfb : ∀ z, (affine T b).run z ≠ z)
    (hn : ¬ HasCycle (affine T a) (affine T b) 4)
    (avoid : ∀ y ∈ activeTargets (P a) (P b) TARGETS, difference T x ≠ y) :
    HasCycle (affine T a) (affine T b) 32 := by
  have h3 (z : F) : T (T (T z)) = z := hc z
  have hd : b-a ≠ 0 := by intro h; apply hne; rw [h,map_zero]
  have hdd : (b-a)+(b-a) ≠ 0 := fun h => hd (hhalf (by simpa using h))
  have hdmin : T (T (b-a)) ≠ b-a := by
    intro h
    apply hne
    exact ((h3 (b-a)).symm.trans (congrArg T h)).symm
  have hdplus : T (T (b-a)) ≠ -(b-a) := by
    intro h
    have h1 : b-a = -(T (b-a)) := (h3 (b-a)).symm.trans ((congrArg T h).trans (map_neg T _))
    have h2 : T (b-a) = -T (T (b-a)) := by
      exact congrArg T h1 |>.trans (map_neg T (T (b-a)))
    have h4 : T (b-a) = b-a := by rw [h2,h,neg_neg]
    exact hne h4
  have hpa2 : P a + P a ≠ 0 := fun h => hpa (halfQ (by simpa using h))
  have hpb2 : P b + P b ≠ 0 := fun h => hpb (halfQ (by simpa using h))
  obtain ⟨ha2,hb2⟩ := gap_two_no_C4 _ _ hfa hfb hn
'''
# membership helper per selected group, discharging only its own if.
conditions=['P a = P b + P b','P a = -P b','P b = P a + P a','P a + P a = P b + P b + P b','P a = P b + P b + P b']
with open('CubicNonzeroTape.lean','w') as f:
 w=lambda s:f.write(s+'\n')
 allg=' '.join(group(k) for k in range(5))
 w(header.replace('TARGETS',allg))
 for i, (s,r,e,P) in enumerate(S):w(f'  let v{i} : F := {tx(e)} + ({fmt(P)})')
 w('  have hret : v32 = v0 := by rfl')
 for k in range(5):
  arg='(j : Fin 3)' if k<2 else ''
  val=selector(k)
  w(f'  have av{k} (h : {conditions[k]}) {arg} : difference T x ≠ {val} := by')
  w('    apply avoid')
  w('    simp only [activeTargets,List.mem_append,if_pos h]')
  w('    exact '+'Or.inl ('*(4-k)+('Or.inr (' if k>0 else '')+('List.mem_ofFn.mpr ⟨j,rfl⟩' if k<2 else 'List.mem_cons_self')+')'*(4-k+(k>0)))
 for i,c in enumerate(map(int,W)):
  s,r,_,_=S[i];j=i+1
  def node(k):return f'{["L","R"][S[k][0]]} {str(bool(S[k][1])).lower()} v{k}'
  w(f'  have e{i} : Edge (affine T a) (affine T b) ({node(i)}) ({node(j)}) := by')
  if c in (0,2):
   w(f'    have h : v{j} = v{i} := by rfl')
   pr=f'Edge.{"cross0" if c==2 else "idEdge _"} v{i}'
   w(f'    rw [h]\n    exact {"Edge.inv ("+pr+")" if s else pr}')
  else:
   k,l=(i,j) if s==0 else (j,i)
   z='ab'[r]
   w(f'    have h : T v{k} + {z} = v{l} := by simp only [v{k},v{l},map_add,map_neg,map_zsmul,map_zero,h3]; abel')
   pr=f'Edge.marked{r} v{k}'
   w(f'    rw [← h]\n    exact {"Edge.inv ("+pr+")" if s else pr}')
 hs=[]
 for bucket in (pure,pureN,nn,mono,mixed):
  for i,j in bucket:
   hs.append(f'h_{i}_{j}')
   w(f'  have h_{i}_{j} : v{i} ≠ v{j} := by\n    intro he')
   if bucket is pure or bucket is pureN or bucket is nn:
    op=False
    if bucket is pure:
     k,u,sg=pure[i,j];z={0:'b-a',1:'T (T (b-a)) + (b-a)',-1:'(b-a) - T (T (b-a))'}[u]
     bad={0:'hd',1:'(fun z => hdplus (eq_neg_of_add_eq_zero_left z))',-1:'(sub_ne_zero.mpr (Ne.symm hdmin))'}[u]
    elif bucket is pureN:
     k,sg=pureN[i,j];z='T (b-a)-(b-a)';bad='(sub_ne_zero.mpr hne)';op=True
    else:k=0;sg=nn[i,j];z='b + T b + T (T b)';bad='nb'
    l,r=(i,j) if sg==1 else (j,i)
    w(f'    have hh : {app(k,z)} = 0 := by')
    expr=f'difference T (v{l}-v{r})' if op else f'v{l}-v{r}'
    w(f'      calc\n        _ = {expr} := by simp only [difference,v{i},v{j},map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel')
    w(f'        _ = 0 := by rw [he] <;> simp [difference]')
    w(f'    exact {bad} ({["hh","T.injective (by simpa using hh)","T.injective (T.injective (by simpa using hh))"][k]})')
   elif bucket is mono:
    r=mono[i,j];l,h=sorted((i,j),key=lambda v:S[v][2]);k='ab'[S[i][1]]
    op=f'(affine T {k}).run'
    expr=f'{op} v{l}' if r==1 else f'{op} ({op} v{l})'
    ne=f'hf{k}' if r==1 else f'h{k}2'
    w(f'    apply {ne} v{l}')
    w(f'    calc\n      {expr} = v{h} := by simp only [affine,v{i},v{j},map_add,map_sub,map_neg,map_zero,map_zsmul,h3]; abel')
    w(f'      _ = v{l} := {"he.symm" if l==i else "he"}')
   else:
    l,r,D,g,k,n=mixed[i,j]
    power=-S[l][2]%3
    fun=['id','T','(fun z => T (T z))'][power]
    he='he' if l==i else 'he.symm'
    w(f'    have heq : difference T x = {fmt(D)} := by')
    w(f'      have h := congrArg {fun} (sub_eq_zero.mpr {he})')
    w(f'      simp only [id,v{l},v{r},map_add,map_sub,map_neg,map_zero,map_zsmul,h3] at h')
    w(f'      have h0 : {fmt(D)} - difference T x = 0 := by simp only [difference]; convert h using 1 <;> abel')
    w('      exact (sub_eq_zero.mp h0).symm')
    u,v=g
    w(f'    have hP0 : ({u} : ℤ) • P a + ({v} : ℤ) • P b = 0 := by')
    w(f'      calc\n        _ = P ({fmt(D)}) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP] <;> abel\n        _ = _ := by rw [← heq] <;> simp [difference,map_sub,hP]')
    if k is None:
     arg='a' if u else 'b'
     s=u or v
     w(f'    apply hp{arg}{"2" if abs(s)==2 else ""}')
     w(f'    {"have h := congrArg Neg.neg hP0" if s<0 else "have h := hP0"}')
     if abs(s)==1:w('    simpa using h')
     else:w(f'    calc\n      _ = {"-" if s<0 else ""}(({u} : ℤ) • P a + ({v} : ℤ) • P b) := by simp only [zero_zsmul,zero_add,add_zero] <;> abel\n      _ = 0 := by simpa using h')
    else:
     w(f'    have hcond : {conditions[k]} := by')
     # algebra solve u•A+v•B=0 by calculating LHS-RHS, or negative.
     lhs,rhs=conditions[k].split(' = ')
     sg=-1 if k==4 else 1
     w('      apply sub_eq_zero.mp')
     w(f'      calc\n        _ = {"-" if sg<0 else ""}(({u} : ℤ) • P a + ({v} : ℤ) • P b) := by abel\n        _ = 0 := by rw [hP0] <;> simp')
     w(f'    exact av{k} hcond '+(f'⟨{n},by decide⟩ ' if k<2 else '')+'heq')
 w(f'  refine ⟨{node(0)},[{",".join(map(node,range(1,32)))}],rfl,?_,?_⟩')
 w('  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,'+','.join(hs)+']')
 w('  · rw [← hret]')
 w('    exact '+''.join(f'.step e{i} (' for i in range(31))+'.edge e31'+')'*31)
 w('#print axioms nonzero_norm_c32_generic\nend OrderTwoSlit')
