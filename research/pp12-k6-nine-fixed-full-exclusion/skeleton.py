from doubled import V,E,I,matchings,pairings,collections,combinations,permutations
from itertools import product,combinations_with_replacement
from functools import cache
ALL=tuple(permutations(V))
M=[]
for n in (0,2,4,6):
 for L in combinations(V,n):
    for F in pairings(tuple(u for u in V if u not in L)):M.append((L,F))
ID={F:i for i,F in enumerate(M)}
assert len(ID)==76
P=[]
for p in ALL:
 P.append(tuple(ID[tuple(sorted(p[u]for u in L)),tuple(sorted(tuple(sorted(p[u]for u in e))for e in F))]for L,F in M))
B=[[i for i,F in enumerate(matchings)if e in F]for e in E]
K=[tuple(I[e]for e in F)for F in matchings]
@cache
def tails(need):
 if not any(need):return ((),)
 opts=[(sum(all(need[j]>0 for j in K[i])for i in B[e]),e)for e in range(15)if need[e]]
 _,e=min(opts);A=[]
 for ins in combinations_with_replacement([i for i in B[e] if all(need[j]>0 for j in K[i])],need[e]):
    n=list(need)
    for i in ins:
       for j in K[i]:n[j]-=1
    if min(n)<0:continue
    for T in tails(tuple(n)):A.append(tuple(sorted(ins+T)))
 assert len(A)==len(set(A))
 return tuple(A)
def raw(prof,alt=False):
 if prof==0:
    loops=[tuple(sorted((ID[R,((R2[0],R2[1]),)],ID[R2,F])))for R in combinations(V,4)for R2 in [tuple(u for u in V if u not in R)]for F in pairings(R)]
 else:
    loops=[tuple(sorted(z)) for B0 in matchings for z in product(*[tuple(ID[L,F]for F in pairings(tuple(x for x in V if x not in L)))for L in B0])]
 out=[]
 for L in loops:
    n=[2]*15
    for i in L:
       for e in M[i][1]:n[I[e]]-=1
    for T in (tails(tuple(n)) if not alt else tails_alt(tuple(n))):out.append(tuple(sorted(T+L)))
 assert len(out)==len(set(out))
 return set(out)
@cache
def tails_alt(n):
 Evolving=list(n);out=[]
 def dfs(i,L):
  if i==15:
   if not any(Evolving):out.append(tuple(L))
   return
  for t in range(min(Evolving[j]for j in K[i])+1):
   for j in K[i]:Evolving[j]-=t
   dfs(i+1,L+[i]*t)
   for j in K[i]:Evolving[j]+=t
 dfs(0,[])
 return tuple(out)
def types(alt=False):
 for t in (0,1):
    L=raw(t,alt);size=len(L);A=[]
    while L:
       F=min(L)
       O={tuple(sorted(p[i]for i in F))for p in P}
       assert O<=L;L-=O;A.append((F,len(O)))
    print('pattern',t,'raw',size,'types',len(A))
    for S,n in A:yield t,S,n
if __name__=='__main__': list(types())
