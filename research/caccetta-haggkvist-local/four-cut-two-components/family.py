from gate import *
def C(t,u):return compat(t,u)
def cliques(L,k,start=0):
 if not k:
  yield tuple(L);return
 for i in range(start,len(T)):
  if all(C(T[i],t) for t in L):yield from cliques(L+[T[i]],k-1,i+1)
def fam(k):
 out=set()
 for roots in cliques([],k):
  options=[[t for t in T if t>r and all(C(t,s)for s in roots if s!=r)]for r in roots]
  masks=[]
  for r,opts in zip(roots,options):
   masks.append([ (r,)+p for j in range(len(opts)+1)for p in combinations(opts,j) if all(any(t[i]!=0 for t in (r,)+p)for i in range(4))])
  for b in product(*masks):
   if all(C(x,y)for a,c in combinations(b,2)for x in a for y in c):out.add(tuple(b))
 return sorted(out)
if __name__=='__main__':
 for k in (4,5,6,7):print(k,len(fam(k)),flush=True)
from itertools import permutations
def canon(b):
 return min(tuple(sorted(tuple(sorted(tuple(t[i] for i in p)for t in a))for a in b)) for p in permutations(range(4)))
def reps(k):
 return sorted(set(map(canon,fam(k))))
