"""Independent column semantics for all-color generalized second-core model."""
import importlib
import sys
from itertools import product
from collections import Counter
from fractions import Fraction as Q

M=importlib.import_module(sys.argv[1] if len(sys.argv)>1 else 'model')
P=(4,8,16,32)
D=int(sys.argv[2]) if len(sys.argv)>2 else 12
F,Y,L,A,B,C,H,w=M.build(D,'T')
wild=(0,)*5
F0=[]
for d in range(3,D+1):
 for U,Mm,S in product(range(d+1),repeat=3):
  if U+Mm+S!=d or d==3 and not S: continue
  for K in range(S+1):
   lo=d+Mm+2*S+K; hi=d+2*Mm+6*S
   if not set(range(lo,hi+1)).intersection(P):F0.append((d,U,Mm,S,K))
assert len(F)==len(set(F)) and set(F)==set(F0)
lm={q:i for i,q in enumerate(L)}
assert len(lm)==len(L)
ix=lambda q:lm[q]
N=len(L)
nil=(0,)*N
face={f:ix(('f',f)) for f in F}
stars=[(z,OC,ix(('y',z,tuple(sorted(OC.items()))))) for z,OC in Y]
assert set(z for z,_,_ in stars)=={0,1,2}
for z,OC,j in stars:
 assert sum(OC.values())==3 and all(type(q)==tuple and len(q)==5 and count>0 for q,count in OC.items())
 assert all(q==wild or q in face and q[0]<=8 and q[1+z]>0 for q in OC)
tx,tu,tm,ts,tk=[ix(('tail',x)) for x in ['x','u','m','s','k']]
chi=[i for i,x in enumerate(L) if x[0]=='chi']; assert len(chi)==1
chi=chi[0]
assert set(face.values())|{j for _,_,j in stars}|{tx,tu,tm,ts,tk,chi}==set(range(N))
assert all(len(r)==N for r in A+C) and len(B)==len(A) and len(C)==len(H)
def row(vals):
 x=list(nil)
 for i,v in vals:
  assert not x[i]
  x[i]=v
 return tuple(x)
du=[(i,f[1]) for f,i in face.items()]
expected=[
 (row(du+[(tu,1)]),3),
 (row([(i,6-f[0]) for f,i in face.items()]+[(tx,6),(tu,-1),(tm,-1),(ts,-1),(chi,-6)]),0),
 (row([(i,f[3]-3*f[4]) for f,i in face.items()]+[(ts,1),(tk,-3)]),0),
 (row([(j,1) for z,_,j in stars if z==0]),1)]
wildcards=[]
for z,t in enumerate([tu,tm,ts]):
 for f,i in face.items():
  if f[0]<=8 and f[1+z]:
   expected.append((row([(i,f[1+z])]+[(j,-OC[f]) for c,OC,j in stars if c==z]),0))
 omega=[(j,OC[wild]) for c,OC,j in stars if c==z]
 assert {k for j,k in omega}=={0,1,2,3}
 assert any(f[0]>=9 and f[1+z]>0 for f in F)
 control=row([(i,f[1+z]) for f,i in face.items() if f[0]>=9]+[(j,-v) for j,v in omega]+[(t,1)])
 # Positive long-face/tail and negative genuine wildcard coefficients explicit.
 assert control[t]==1 and any(control[i]>0 for i in face.values())
 assert {control[j] for j,v in omega}=={0,-1,-2,-3}
 assert not any(control[t0] for t0 in [tu,tm,ts] if t0!=t)
 expected.append((control,0))
 print('center',z,'star columns',len(omega),'wild 0/1/2/3 histogram',sorted(Counter(k for j,k in omega).items()),
       'long-face positive columns',sum(control[i]>0 for i in face.values()),flush=True)
 assert sum(k==3 for _,k in omega)==1
 assert omega and len(omega)==sum(c==z for c,_,_ in stars)
 wildcards.append(control)
assert Counter((tuple(r),b) for r,b in zip(A,B))==Counter(expected)
# Sum all corner-incidence rows for each center: exactly 3 star corners.
for z,t in enumerate([tu,tm,ts]):
 selected=[r for r,b in expected[4:] if r[t]==1 or any(r[j]<0 for c,_,j in stars if c==z)]
 total=[sum(r[i] for r in selected) for i in range(N)]
 direct=row([(i,f[1+z]) for f,i in face.items()]+[(j,-3) for c,_,j in stars if c==z]+[(t,1)])
 assert tuple(total)==direct
print('all equality rows and all center-incidence column identities agree',len(A),N,flush=True)
assert tuple(w)==row([(i,-f[3]) for f,i in face.items()]+[(ts,-1)])
_,_,L2,_,_,_,_,w2=M.build(D,'N')
assert L==L2
assert tuple(w2)==row([(i,-f[0]) for f,i in face.items()]+[(tu,-1),(tm,-1),(ts,-1)])
print('both objectives, signed Euler column and symbolic RHS agree',flush=True)
# Reconstruct all pair admissibility by explicit endpoint labels and three
# choices per shared S (neither long, first long, second long).
from functools import lru_cache
@lru_cache(None)
def literal(f,g,clean=False):
 for ends in product(range(1 if clean else 0,3),repeat=2):
  k=ends.count(2)
  counts=[ends.count(i) for i in range(3)]
  if any(t>min(f[i+1],g[i+1]) for i,t in enumerate(counts)):continue
  for flags in product(range(3),repeat=k):
   a=f[4]-flags.count(1);b=g[4]-flags.count(2)
   if not(0<=a<=f[3]-k and 0<=b<=g[3]-k):continue
   D=f[0]+g[0]-2;M=f[2]+g[2]-counts[1];S=f[3]+g[3]-k;K=a+b+flags.count(0)
   if all(not(D+M+2*S+K<=p<=D+2*M+6*S) for p in P):return True
 return False
S0=[f for f in F if f[1]==0 and f[0]<=8]; assert len(S0)==9
O=[f for f in F if f not in S0]
assert all(not literal(f,g,True) for f in S0 for g in S0)
C0=[row([(tx,D+1),(tu,-1),(tm,-1),(ts,-1)]),row([(tk,1),(ts,-1)])]
qmap={g:{f for f in S0 if literal(f,g,True)} for g in O}
for bits in product((0,1),repeat=len(S0)):
 subset={f for f,v in zip(S0,bits) if v}
 if not subset:continue
 C0.append(row([(face[f],f[0]) for f in subset]+[(face[g],-((g[0]-g[1])//2)) for g in O if qmap[g]&subset]+[(tm,-Q(1,2)),(ts,-Q(1,2))]))
# Instead of trusting the clique generator, recover families from positive
# supports of the supplied density rows. Then independently verify all
# allowed pair tests and recompute the corresponding Hall rows.
N0=len(C0)
Ctail=C[N0:]
assert len(Ctail)%2==0
fam=[]
for r in Ctail[:len(Ctail)//2]:
 G={f for f,j in face.items() if r[j]>0}
 assert G and all(f[0]<=8 for f in G)
 assert all(not literal(f,g) for f in G for g in G)
 expected=row([(i,2*f[0] if f in G else -f[0]) for f,i in face.items()]+[(tu,-1),(tm,-1),(ts,-1)])
 assert tuple(r)==expected
 fam.append(G)
 C0.append(expected)
for G in fam:
 C0.append(row([(face[f],f[0]) for f in G]+
               [(face[g],-(g[0]//2)) for g in F if g not in G and any(literal(f,g) for f in G)]+
               [(tu,-Q(1,2)),(tm,-Q(1,2)),(ts,-Q(1,2))]))
assert Counter(map(tuple,C))==Counter(C0)
assert all(not x for x in H)
# Separately compare both executables' pair predicates on every used edge.
assert all(M.adj(f,g)==literal(f,g,True) for f in S0 for g in O)
any_cmp={(f,g) for G in fam for f in G for g in F}
assert all(M.anyadj(f,g)==literal(f,g) for f,g in any_cmp)
print('all inequality columns agree: tail controls,',len(S0),'clean states,',len(fam),'families,',len(C),'rows; pair oracle',len(any_cmp),flush=True)
# Verify certificates without relying on model verifier's symbolic manipulations.
from pathlib import Path
import json
src=Path(M.__file__).with_name('CERTIFICATES.json')
if src.exists():
 cert=json.loads(src.read_text())
 co={}
 for obj,cost in [('T',w),('N',w2)]:
  e={i:Q(a,b) for i,a,b in cert[obj]['equalities']}
  q={i:Q(a,b) for i,a,b in cert[obj]['inequalities']}
  assert all(qi<=0 for qi in q.values())
  for j in range(N):
   if j==chi:continue
   assert sum(A[i][j]*v for i,v in e.items())+sum(C[i][j]*v for i,v in q.items())<=cost[j]
  coef_b=-(3*e.get(0,0)+e.get(3,0))/3
  coef_chi=2*e[1]
  co[obj]=coef_b,coef_chi
 print('signed rational certificates',co,flush=True)
 assert co=={'T':(Q(1117,438),Q(636,73)),'N':(Q(309197,78681),Q(311090,26227))}
 n,h=co['N']
 for c,b0,b1 in [(1,7,8),(0,5,6)]:
  low=next(n0 for n0 in range(4,100,2) if (n0//2+c)*(n0//2+c-1)>=3*n0)
  def window(B):return tuple(n0 for n0 in range(low,100,2) if n0<=n*B-h*c)
  print('chi, b, exact bound, admissible N',c,b0,n*b0-h*c,window(b0),flush=True)
  print('chi, b, exact bound, admissible N',c,b1,n*b1-h*c,window(b1),flush=True)
 print('literal semantic audit passed',flush=True)
