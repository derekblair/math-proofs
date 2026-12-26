from ast import literal_eval
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import re,sys
limit=9
def normalized(n,E):
    adj=[set() for _ in range(n)]
    for u,v in E: adj[u].add(v);adj[v].add(u)
    groups=defaultdict(list)
    for i,z in enumerate(adj):groups[len(z)].append(i)
    e=set(E)
    best=None
    for pp in product(*[permutations(v) for k,v in sorted(groups.items())]):
        p=[i for P in pp for i in P]
        a=tuple((i,j) for i,j in combinations(range(n),2) if tuple(sorted((p[i],p[j]))) in e)
        if best is None or a<best:best=a
    return best
def kernel(n,E):
    adj=[set() for _ in range(n)]
    for u,v in E:adj[u].add(v);adj[v].add(u)
    hubs=[u for u in range(n) if len(adj[u])>2]
    if not hubs:return ('cycle',n)
    seen=set(); seg=[]
    for u in hubs:
        for v in adj[u]:
            if frozenset((u,v)) in seen:continue
            p,q,l=u,v,1
            seen.add(frozenset((p,q)))
            while q not in hubs:
                p,q=q,next(iter(adj[q]-{p}));l+=1
                seen.add(frozenset((p,q)))
            assert u!=q
            seg.append((u,q,l))
    assert len(seen)==len(E) and sum(l for _,_,l in seg)==len(E)
    def encode(p):
        d=dict(zip(p,range(len(p))))
        z=Counter((min(d[u],d[v]),max(d[u],d[v]),l) for u,v,l in seg)
        return tuple(sorted(k+(m,) for k,m in z.items()))
    return len(hubs),min(map(encode,permutations(hubs)))
levels=defaultdict(dict)
for k in range(3,limit+1):
    E=tuple(sorted((min(i,(i+1)%k),max(i,(i+1)%k)) for i in range(k)))
    levels[k][('cycle',k)]=(k,E)
for k in range(3,limit+1):
    for q,(n,E) in levels[k].items():
        for u,v in combinations(range(n),2):
            for l in range(1,limit-k+1):
                if l==1 and (u,v) in E:continue
                ar=(u,)+tuple(range(n,n+l-1))+(v,)
                F=tuple(sorted(set(E)|{tuple(sorted(x)) for x in zip(ar,ar[1:])}))
                h=n+l-1
                c=kernel(h,F)
                if c not in levels[k+l]:levels[k+l][c]=(h,F)
def prior(file):
    exist=set()
    for line in Path(file).read_text().splitlines():
        p=re.match(r'^(\(.*\)) \d+ \(',line)
        if p:
            try: exist.add(literal_eval(p.group(1)))
            except (ValueError,SyntaxError):pass
    return exist
A=prior(sys.argv[1])
assert len(A)==58
print("OLD",len(A))
for k,L in sorted(levels.items()):
    absent=sorted(set(L)-A,key=str)
    assert len(L)==[1,1,2,4,7,16,42][k-3]
    assert len(absent)==(15 if k==9 else 0)
    print("EDGES",k,"COUNT",len(L),"P10 ABSENT",len(absent))
    for c in absent:
        n,E=L[c];print("MISSING",c, "deg", sorted(sum(u in e for e in E) for u in range(n)), "edges",normalized(n,E))
assert sum(map(len,levels.values()))==73
print("TOTAL",sum(map(len,levels.values())))
from math import factorial
def aut(n,E):
    adj=[set() for _ in range(n)]
    for u,v in E:adj[u].add(v);adj[v].add(u)
    d=defaultdict(list)
    for i,a in enumerate(adj):d[len(a)].append(i)
    z=0
    # Fixed preimages are ordered by numerical labels; images permute within equal degrees.
    B=[j for k,A in sorted(d.items()) for j in A]
    E=set(E)
    for p in product(*map(permutations,[A for k,A in sorted(d.items())])):
      P=dict(zip(B,[x for q in p for x in q]))
      z+=all(tuple(sorted((P[u],P[v]))) in E for u,v in E)
    assert z and factorial(n)%z==0
    return z
labeled=Counter()
for m,L in levels.items():
    for n,E in L.values():
      labeled[n,m]+=factorial(n)//aut(n,E)
if len(sys.argv)>2:
    given=Counter({(n,m):c for n,m,c in (map(int,x.split()) for x in Path(sys.argv[2]).read_text().splitlines())})
    assert labeled==given,(labeled,given)
for (n,m),ct in sorted(labeled.items()):print('ORBIT',n,m,ct)
print('INDEPENDENT-LABELED-COMPLETENESS-PASS')
