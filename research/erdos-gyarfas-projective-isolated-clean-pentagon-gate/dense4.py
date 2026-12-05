from local import *
# targets mutually nonadjacent: all quads, plus heavy pentagons.
DENSE=(P[6],P[7],P[8],P[9])
targets=((10,A),(5,B))+tuple((2,p) for p in DENSE)
def candidates(F):
 out=set()
 for cost,T in targets:
  if len(F)==7 and cost==10:continue
  for u,v in combinations_with_replacement(sorted(set(T)),2):
   if (g:=diff(T,(u,v))) is None:continue
   for a in {v for p in sector(u) for v in p}:
    for b in {v for p in sector(v) for v in p}:
     q=(third(u,a),third(v,b))
     if None in q:continue
     if (r:=diff(F,(a,b))) is None:continue
     if not ok(r+g+q):continue
     out.add((cost,tuple(sorted((a,b))),tuple(sorted(g+q))))
 return sorted(out)
def cert(F, C):
 # check every subset, and use literal disjoint interface resources.
 idx={}
 M=len(C)
 for r in range(1,1<<M):
  pk=tuple(i for i in range(M) if r>>i&1)
  take=tuple(q for i in pk for q in C[i][1])
  shell=tuple(q for i in pk for q in C[i][2])
  if (x:=diff(F,take)) is None or not ok(x+shell):return False
 return True
if __name__=="__main__":
 for d in range(7,11):
  best=(0,None,None)
  for F in H.get(d,tuple(t for t in combinations_with_replacement(range(6),d) if ok(t))):
   G=candidates(F)
   def f(i,L,cur):
    global best
    if cur>best[0]:best=cur,F,L
    if len(L)==d//2:return
    for j in range(i,len(G)):
     T=L+[G[j]]
     if cert(F,T):f(j,T,cur+G[j][0])
   f(0,[],0)
  assert best[0]=={7:5,8:20,9:30,10:30}[d],(d,best)
  print(d,best,flush=True)
