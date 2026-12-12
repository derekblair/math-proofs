"""Exact comparison to the original STS for all triple-bearing variants and root-0 controls."""
import json
from itertools import combinations,permutations
from independent import bits
def third(T):
 return {tuple(sorted(p)):next(u for u in t if u not in p)for t in T for p in combinations(t,2)}
def plan(O):
 for s in combinations(range(27),3):
  U=set(s);steps=[]
  while True:
   now=next(((O[a,b],a,b)for a,b in combinations(sorted(U),2)if O[a,b] not in U),None)
   if now is None:break
   x,a,b=now;U.add(x);steps.append(now)
  if len(U)==27:return s,steps
 raise AssertionError('no three-point generator for the original')


def compare(path,label):
 q=json.load(open(path))
 old={tuple(t)for C in q['parallel']for t in C}
 R0={frozenset(tuple(t)for t in C)for C in q['orthogonal'][0]}
 cross=set.union(*(set(C)for C in R0))
 source=third(old)
 G,steps=plan(source)
 for system in json.load(open(label+'-SYSTEMS.json')):
  if label!='ROOT0' and not system.get('triples'):continue
  new=cross|{tuple(9*g+v for v in bits(a))for g,U in enumerate(system['internal'])for a in U}
  S=third(new);n=0;nn=0
  for e in permutations(range(27),3):
   f=dict(zip(G,e));used=set(e)
   for x,a,b in steps:
    u=S[tuple(sorted((f[a],f[b])))]
    if u in used:break
    f[x]=u;used.add(u)
   else:
    if any(tuple(sorted(f[v]for v in t)) not in new for t in old):continue
    n+=1
    Z={frozenset(tuple(sorted(f[v]for v in t))for t in C)for C in R0}
    if Z==R0:nn+=1
  print(label,'original',new==old,'true triples',system.get('triples',0),
        'STS isomorphisms from original',n,'preserving literal aux',nn,flush=True)
if __name__=='__main__':
 for i,p in enumerate(('THREE-WITNESS.json','ROOT1.json','ROOT2.json')):
  compare(p,'ROOT'+str(i))
