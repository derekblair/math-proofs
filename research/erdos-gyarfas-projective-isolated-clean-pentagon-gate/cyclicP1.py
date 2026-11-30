from local import *
from selector import allowed
from itertools import permutations,combinations
TARGET={1:(15,P[1]),10:(30,A),11:(15,B),**{j:(15,P[j]) for j in (2,3,4)},5:(10,P[5]),**{j:(6,P[j]) for j in (6,7,8,9)}}
OKPAIR={frozenset((1,10)),frozenset((2,4)),frozenset((3,4)),frozenset((4,)),frozenset((2,10)),frozenset((5,10))}
DANGER=('00000001','00011133','000001133','000111113','0000011113','0001111111','0113333333','00000111111','00013333333','00112333333','00113333333')
def candidates(F,a,b):
 R=set()
 for j,(cost,T) in TARGET.items():
  if j==1 and not allowed(F):continue
  for u in {i for s in sector(a) for i in s}:
   for v in {i for s in sector(b) for i in s}:
    if j in (2,3,4) and not (u in (2,3) or v in (2,3)):continue
    if j==5 and (u,v)!=(1,1):continue
    A=diff(T,(u,v))
    if A is None:continue
    q=(third(a,u),third(b,v))
    if None in q:continue
    B=diff(F,(a,b))
    if not ok(B+A+q):continue
    R.add((j,cost,(u,v),tuple(sorted(A+q))))
 return sorted(R)
for txt in DANGER:
 F=tuple(map(int,txt))
 n=len(F);lim=30*(n-6)
 mx=[0,None,0]
 cache={(a,b):candidates(F,a,b) for a,b in product(set(F),repeat=2) if diff(F,(a,b)) is not None}
 def wordrot(w):return w==min(t[j:]+t[:j] for t in (w,w[::-1]) for j in range(len(w)))
 for W in set(permutations(F)):
  if not wordrot(W):continue
  opt=[cache[(W[i],W[(i+1)%n])] for i in range(n)]
  if sum(max((o[1] for o in L),default=0) for L in opt)<=lim:continue
  def rec(i,chosen,mass):
   if mass+sum(max((o[1] for o in L),default=0) for L in opt[i:])<=lim:return
   if i==n:
    idx={a:o for a,o in chosen}
    if any(o[0]==1 and (a-1)%n in idx and (a+1)%n in idx for a,o in chosen):return
    if mass>mx[0]:mx[:]=[mass,(W,chosen[:]),mx[2]+1]
    return
   rec(i+1,chosen,mass)
   for o in opt[i]:
    j,m,uv,_=o
    cc=[*chosen,(i,o)]
    if len(chosen):
     k,last=chosen[-1]
     if k+1==i and (frozenset((j,last[0])) not in OKPAIR or (last[2][1],uv[0]) not in sector(W[i])):continue
     k0,first=chosen[0]
     if i==n-1 and k0==0 and (frozenset((j,first[0])) not in OKPAIR or (uv[1],first[2][0]) not in sector(W[0])):continue
    valid=True
    for s in range(1<<len(chosen)):
     L=[c for t,c in enumerate(cc[:-1]) if s>>t&1]+[cc[-1]]
     if len(L)<2:continue
     if any(frozenset((x[1][0],y[1][0])) in OKPAIR for x,y in combinations(L,2)):continue
     drop=tuple(a for a,_ in L for a in (W[a],W[(a+1)%n]))
     if (rem:=diff(F,drop)) is None:continue
     if not ok(rem+tuple(a for _,c in L for a in c[3])):valid=False;break
    if valid:rec(i+1,cc,mass+m)
  rec(0,[],0)
 if txt=='00000001':assert mx[0]==75
 else:assert mx[0]==0,(txt,lim,mx)
 print(txt,'above',lim,'maximum relaxed overload',mx[0],flush=True)
