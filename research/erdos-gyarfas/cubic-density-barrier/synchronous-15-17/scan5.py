from commonN import *
from itertools import combinations

def all2factor(E):
 A=[set() for v in range(N)]
 for a,b in E:A[a].add(b);A[b].add(a)
 def f(A,r,sol):
  if any(len(a)<d for a,d in zip(A,r)):return
  if not any(r):
   yield sol;return
  u=min((u for u in range(N) if r[u]),key=lambda u:(len(A[u])-r[u],len(A[u]),u))
  for p in combinations(A[u],r[u]):
   B=[a.copy() for a in A];d=r[:]
   for v in B[u]:B[v].remove(u)
   B[u].clear();d[u]=0
   for v in p:d[v]-=1
   for v in p:
    if not d[v]:
     for w in B[v]:B[w].remove(v)
     B[v].clear()
   yield from f(B,d,sol+[(u,v) for v in p])
 yield from f(A,[2]*N,[])
hist=Counter();zstat=Counter();rem=0;alive=0;sizes=Counter();alive5=0;beyond=Counter();layouts=[]
for s in open('seed'+str(N)+'.g6'):
 for C,F in factors(graph6(s)):
  E=[edge(u,v) for c in C for u,v in edges_of(c)]
  L=[prepend_l(E),append_l(F)]
  f=bans(L)
  Z=[e for e in combinations(range(N),2) if e not in f]
  mind=min(sum(i in e for e in Z) for i in range(N));hist[mind]+=1
  if mind>=2:
   vecs=list(all2factor(Z))
   if vecs:
    rem+=1;zstat[(len(Z),tuple(map(len,cyc(F))))]+=1
    sizes[len(vecs)]+=1
   for vec in vecs:
    if not cycle_new(L+[append_l(vec)]):
     alive+=1
     H=L+[append_l(vec)]
     fb=bans(H);Q=[e for e in combinations(range(N),2) if e not in fb]
     if min(sum(i in e for e in Q) for i in range(N))>=2:
      for v in all2factor(Q):
       beyond[len(Q)]+=1
       if not cycle_new(H+[append_l(v)]):
        alive5+=1; print("WITNESS5",H+[append_l(v)],flush=True)
        open('witness5-'+str(N)+'.json','w').write(json.dumps(H+[append_l(v)])); sys.exit()
     if alive<=1:layouts.append(H)
print(hist,rem,zstat,sizes,"total factors",sum(k*v for k,v in sizes.items()), "genuine extensions",alive,"fifth candidates",beyond,"genuine five",alive5)
if layouts:open("witness4-"+str(N)+".json","w").write(json.dumps(layouts[0]))
