from local import *
from p5probe import maxflows,p5,candidates
def specials(F):
 out=set()
 for j in (2,3,4):
  T=P[j]
  s=next(x for x in T if x in (2,3))
  for u in sorted(set(T)):
   if u in (2,3):continue
   hidden=diff(T,(u,s))
   if hidden is None:continue
   for t in {a for b in sector(s) for a in b}:
    q=third(s,t)
    r=diff(F,(u,t))
    if r is not None and ok(r+hidden+(u,q)):out.add((u,t,j))
 return out
DANGER=[]
for d in range(7,12):
 best=0;bad=[];h={}
 for F in H.get(d,tuple(t for t in combinations_with_replacement(range(6),d) if ok(t))):
  O=specials(F)
  if not O:continue
  cap=sum(F.count(s) for s in set(v for u,v,j in O))
  a,t=maxflows(F,candidates(F))
  b,u=maxflows(F,p5(F))
  v=3*a+b+15*cap
  best=max(best,v)
  if v>30*(d-6):bad.append((v,F,t,cap,O))
 print(d,best,len(bad),bad[:8],flush=True)

 DANGER.extend("".join(map(str,F)) for _,F,_,_,_ in bad)
assert DANGER==["00011133","000111113","0113333333","00013333333","00112333333","00113333333"]
