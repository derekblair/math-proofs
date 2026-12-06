from p5probe import maxflows,p5,candidates
from local import *
from selector import allowed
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
def p1(F):
 if not allowed(F):return []
 out=[]
 for a,b in ((0,0),(0,1)):
  v=diff(F,(a,b));w=diff(P[1],(a,b))
  if v is not None and ok(v+P[1]): # P1 tags appear unchanged when reinserted; v subtracts shared vertices.
   out.append((15,(a,b),P[1]))
 return out
if __name__=="__main__":
 DANGER=[]
 for n in range(8,12):
  mx=0
  for F in H.get(n,tuple(t for t in combinations_with_replacement(range(6),n) if ok(t))):
   O=specials(F)
   cap=sum(F.count(s) for s in set(v for u,v,j in O))
   a,t=maxflows(F,candidates(F))
   b,u=maxflows(F,p5(F))
   c,v=maxflows(F,p1(F))
   z=3*a+b+15*cap+c
   if z>30*(n-6):DANGER.append((''.join(map(str,F)),z,c))
   mx=max(mx,z)
  print(n,mx,len([v for v in DANGER if len(v[0])==n]),flush=True)
 print(DANGER)
 assert [t for t,_,_ in DANGER]==['00000001','00011133','000001133','000111113','0000011113','0001111111','0113333333','00000111111','00013333333','00112333333','00113333333']
