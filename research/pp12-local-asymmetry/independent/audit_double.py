"""Independent physical quotient for the two repeated C6 supports."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
from ast import literal_eval
import sys
from skeleton_census import run

A,B=1880,14467
T=(A,A,B,B)
E=tuple(combinations(range(6),2));J={p:i for i,p in enumerate(E)}
K=tuple(combinations(range(12),2));I={p:i for i,p in enumerate(K)}
allK=(1<<66)-1
edge=lambda a,b: 1<<I[tuple(sorted((a,b)))]
def bt(z):
 while z:
  q=z&-z;yield q.bit_length()-1;z^=q
def edges(s):return [E[i] for i in bt(s)]
def pm(m,p):
 return sum(1<<J[tuple(sorted((p[u],p[v])))] for u,v in edges(m))
def word(w,p):
 return sum(1<<p[v] for v in bt(w&63))|(pm(w>>6,p)<<6)
def recolour(col,p,bits):
 return tuple(sorted(apply(x,p,bits) for x in col))
@lru_cache(None)
def action(p,bits):
 pp=[2*p[v//2]+((v&1)^((bits>>(v//2))&1)) for v in range(12)]
 i=[edge(pp[u],pp[v]) for u,v in K]
 return [[sum(i[j+k] for k in range(8) if j+k<66 and b>>k&1) for b in range(256)] for j in range(0,66,8)]
def apply(x,p,bits):
 return sum(t[(x>>(8*j))&255] for j,t in enumerate(action(p,bits)))
idp=tuple(range(6))
def moved(s):
 mask={}
 ed=edges(s)
 adj=[sorted(v for a,b in ed for u,v in ((a,b),(b,a)) if u==i) for i in range(6)]
 assert all(len(x)==2 for x in adj)
 for bits in range(64):
  def at(u,v):return ((bits>>u)&1)^adj[u].index(v)
  m=sum(edge(2*u+at(u,v),2*v+at(v,u)) for u,v in ed)
  n=apply(m,idp,63)
  assert m&n==0
  align=sum(1<<j for j,(u,v) in zip(bt(s),ed) if at(u,v)^at(v,u))
  mask[align]=tuple(sorted((m,n)))
 assert len(mask)==32 and len(set(mask.values()))==32
 # Choose the physical moved pair only once per unordered complementary pair.
 doubled={tuple(sorted(p+mask[z^s])) for z,p in mask.items()}
 assert len(doubled)==16 and all(len(set(q))==4 for q in doubled)
 return doubled
D,E2=moved(A),moved(B)
unused=list(bt(((1<<15)-1)^(A|B)))
assert not A&B and len(unused)==3
def fixed(S):
 W=set()
 for p in range(8):
  first=0;out=[]
  for w in S:
   m=sum(edge(2*v,2*v+1) for v in bt(w&63))
   for j in bt(w>>6):
    k=unused.index(j);u,v=E[j]
    b=((p>>k)&1)^((first>>k)&1)
    m|=edge(2*u,2*v+b)|edge(2*u+1,2*v+(1^b));first|=1<<k
   out.append(m)
  W.add(tuple(sorted(out)))
 return W
raw,L=run(T);assert raw==5 and len(L)==4
prim={};given=defaultdict(set)
for line in Path(sys.argv[2]).read_text().splitlines():
 if not line.startswith('skeleton 295 '):continue
 _,_,k,h,n,*hist=line.split();prim[int(k)]=(int(h),int(n),literal_eval(' '.join(hist)))
for line in Path(sys.argv[1]).read_text().splitlines():
 if not line.startswith('295 '):continue
 i,k,*P=map(int,line.split())
 X=tuple(sorted(sum(edge(a,b) for a,b in zip(P[j:j+12:2],P[j+1:j+12:2])) for j in range(0,132,12)))
 assert X not in given[k];given[k].add(X)
tested=0;grand=0
for k,(S,h) in enumerate(L):
 W=fixed(S)
 pool={tuple(sorted(x+y+z)) for x,y,z in product(D,E2,W)}
 assert len(pool)==len(D)*len(E2)*len(W)
 for x in pool:
  assert len(x)==len(set(x))==11 and sum(x)==allK
  assert all(m.bit_count()==6 for m in x)
 symbols=[p for p in permutations(range(6))
           if tuple(sorted([pm(A,p),pm(B,p)]))==(A,B) and tuple(sorted(word(w,p) for w in S))==S]
 assert len(symbols)==h
 swapped=sum(pm(A,p)==B for p in symbols)
 left=set(pool);hist=Counter();matched=0;edges0=0
 while left:
  x=min(left)
  orb=set()
  # Full physical group acting on unlabeled colors, common flip cut off by bit0=0.
  for p in symbols:
   for g in range(0,64,2):
    y=recolour(x,p,g);assert y in pool
    orb.add(y);edges0+=1
  assert orb<=left and (32*h)%len(orb)==0
  left-=orb;stab=32*h//len(orb);hist[stab]+=1
  n=len(orb&given[k]);assert n==(stab==1);matched+=n
 assert prim[k]==(h,matched,dict(hist))
 grand+=matched;tested+=edges0
 print(k,'full literal pool',len(pool),'block stablizer',h,'block exchanges',swapped,
       'physical images checked',edges0,'stabilizers',sorted(hist.items()),'matched deposited roster',matched)
assert grand==24
print('two repeated C6 supports:',len(L),'skeletons',grand,'free literal orbits',tested,'checked physical images')
