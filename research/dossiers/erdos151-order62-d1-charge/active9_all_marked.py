"""Exact all-marked k=0 support enumeration, both locations of a's D."""
from itertools import combinations,combinations_with_replacement,permutations,product
from functools import cache
import json,sys
@cache
def profiles(anchor, m, oldtot, s):
 es=[]
 for t in range(4):
  if anchor=='ghost' and t:continue
  for tail in combinations_with_replacement(range(3 if s else 4),9-(anchor=='old')):
   if anchor=='old' and s and t==3:continue
   q=(t,)+tail if anchor=='old' else tail
   if sum(x.bit_count() for x in q)!=m:continue
   if q.count(3)>2:continue
   through=tuple(v.bit_count()+int(i==0 and anchor=='old') for i,v in enumerate(q))
   slack=27-oldtot
   for losses in combinations_with_replacement(range(9),slack):
    ds=tuple(3-v-losses.count(i) for i,v in enumerate(through))
    if min(ds)<0: continue
    if any((q[i],ds[i])>(q[i+1],ds[i+1]) for i in range(anchor=='old',8)):continue
    es.append((q,ds))
 return es

def adj(a,u,v):return (a[u]>>v)&1
def push(a,u,v):
 a[u]^=1<<v;a[v]^=1<<u
def addok(a,u,v):
 if a[u]>>v&1 or a[u]&a[v]:return False
 for w in range(12):
  if w in (u,v):continue
  if a[w]>>v&1 and (a[w]&a[u]).bit_count()>=2:return False
  if a[w]>>u&1 and (a[w]&a[v]).bit_count()>=2:return False
 return True
def gen(q,ds,s,anchor):
 a=[0]*12
 for u,v in [(9,0 if anchor=='old' else 10)]+([(10,11)] if s else []):
  push(a,u,v)
 for u,t in enumerate(q):
  for f in range(2):
   if t>>f&1:
    if not addok(a,u,10+f):return
    push(a,u,10+f)
 ds=list(ds)
 T=[]
 def step():
  if not any(ds):
   yield tuple(T);return
  best=None
  for i,n in enumerate(ds):
   if not n:continue
   o=[j for j in range(9) if j!=i and ds[j] and addok(a,i,j)]
   if n>len(o):return
   c=(len(o)-n,-n,i,o)
   if best is None or c<best:best=c
  _,_,i,opts=best
  d=ds[i];ds[i]=0
  for vs in combinations(opts,d):
   for v in vs:
    if not addok(a,i,v):break
    push(a,i,v);ds[v]-=1
    T.append(tuple(sorted((i,v))))
   else:
    yield from step()
    v=None
   for vv in vs:
    if vv==v:break
    push(a,i,vv);ds[vv]+=1
   l=len(vs) if v is None else vs.index(v)
   if l:del T[-l:]
  ds[i]=d
 yield from step()

def main():
 needed=[]
 for anchor,s in product(('old','ghost'),range(2)):
  for H in range(11,13+(anchor=='ghost')):
   m=H-2*s-(1 if anchor=='old' else 2)
   cells={}
   for q,ds in profiles(anchor,m,38-H,s):
    before=([(9,0 if anchor=='old' else 10)]+([(10,11)] if s else [])+
      [(u,10+j) for u,bits in enumerate(q) for j in range(2) if bits>>j&1])
    groups={}
    for i,p in enumerate(zip(q,ds)):groups.setdefault(p+(i==0 and anchor=='old',),[]).append(i)
    groups=list(groups.values())
    seen=set()
    total=0
    for T in gen(q,ds,s,anchor):
     T=tuple(sorted(T));total+=1
     if T in seen:continue
     for P in product(*(permutations(g) for g in groups)):
      mp={i:j for G,Q in zip(groups,P) for i,j in zip(G,Q)}
      seen.add(tuple(sorted(tuple(sorted((mp[u],mp[v]))) for u,v in T)))
     D=tuple(sorted(tuple(sorted(e)) for e in before+list(T)))
     assert len(D)==19 and len(set(D))==19 and sum(9 in e for e in D)==1
     cells.setdefault(D,(q,ds))
   print(anchor,s,H,len(cells),flush=True)
   needed.extend((anchor,s,H,q,ds,D) for D,(q,ds) in sorted(cells.items()))
 print('TOTAL',len(needed),flush=True)
 Path=__import__('pathlib').Path
 if '--regen' in sys.argv:Path('active9-all-marked.json').write_text(json.dumps(needed)+'\n')
 else:assert json.loads(Path('active9-all-marked.json').read_text())==json.loads(json.dumps(needed))
if __name__=='__main__':main()
