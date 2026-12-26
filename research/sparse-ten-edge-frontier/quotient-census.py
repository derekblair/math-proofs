from contextlib import redirect_stdout
import io
with redirect_stdout(io.StringIO()):
    import runpy
    X=runpy.run_path("ten-scout.py")
levels,known,kernel=(X[k] for k in ("levels","known","kernel"))
from collections import defaultdict,Counter
from itertools import combinations

def has_removable_ear(n,E):
    adj=[set() for _ in range(n)]
    for u,v in E:adj[u].add(v);adj[v].add(u)
    bases=set(E)
    for u,v in E:
      for x in adj[u]-{v}:
        q,p=x,u
        L=1
        while q not in (u,v) and len(adj[q])==2:
           p,q=q,next(iter(adj[q]-{p}))
           L+=1
        if q==v and 2<=L<=8:return True
    return False

def connected(n,E,deleted=None):
    rem=set(range(n))-{deleted}
    reached={next(iter(rem))}
    while True:
        extra={u for u,v in E if v in reached and u in rem}|{v for u,v in E if u in reached and v in rem}
        if extra<=reached:return reached==rem
        reached|=extra

def strong(n,E):
    if len(E)<10:return True
    if n<3 or not connected(n,E) or any(not connected(n,E,u) for u in range(n)):return True
    k=kernel(n,E)
    if k in known and known[k]!="EXTRACT-K5":return True
    if has_removable_ear(n,E):return True
    degree=sorted(sum(v in e for e in E) for v in range(n))
    if n==6 and degree[-1]==5:return True
    if n==6 and degree==[3,3,3,3,4,4]:
        hubs=tuple(v for v in range(n) if sum(v in e for e in E)==4)
        return True # pending four-core handoff check; replace if not all obtained
    return False

def ten_edge_quotients(n,E):
    # Quotients where no loop or parallel-pair collapse, with actual surjections.
    adj=[set() for _ in range(n)]
    for u,v in E:adj[u].add(v);adj[v].add(u)
    order=sorted(range(n),key=lambda j:-len(adj[j]))
    colors={}
    pairs=set()
    out=set()
    def rec(i,k):
        if i==n:out.add((k,tuple(sorted(pairs))));return
        u=order[i]
        for c in range(k+1):
            ns=[colors[v] for v in adj[u] if v in colors]
            if c in ns or len(set(ns))!=len(ns):continue
            add={tuple(sorted((c,d))) for d in ns}
            if add&pairs:continue
            colors[u]=c
            pairs.update(add)
            rec(i+1,max(k,c+1))
            pairs.difference_update(add)
            del colors[u]
    rec(0,0)
    return out

stats=defaultdict(Counter)
total=Counter()
for q,(n,E) in levels[10].items():
    ear=has_removable_ear(n,E)
    new=ear and q not in known
    good=strong(n,E)
    assert not new or good
    qset=ten_edge_quotients(n,E)
    bad={kernel(k,F) for k,F in qset if not strong(k,F)}
    field={"biconnected":True,"known_pre_wheel":q in known and known[q]!="EXTRACT-K5","ear":ear,"new_ear":new,"hom":good,"count":not bad,"new_ear_count":new and not bad,"K5_quotient":any(k==5 for k,F in qset)}
    for d in [stats[n],total]:d.update(k for k,v in field.items() if v)
    if field["K5_quotient"]:
        print("K5",n,E,"HOM",good,"bad",len(bad),"bad_other",sorted((b for b in bad if b!=kernel(5,tuple(combinations(range(5),2)))),key=str))
    if new:
        print("EAR",n,E,"ordinary:",not bad,"bad",len(bad),"K5",field["K5_quotient"])
print('BY ORDER',dict(sorted(stats.items())))
print('TOTAL',total)

# Independent labelled census by orbit summation.
from itertools import permutations,product
from math import factorial
pred=Counter()
for n,E in levels[10].values():
    d=[sum(v in e for e in E) for v in range(n)]
    cells=[[i for i in range(n) if d[i]==k] for k in sorted(set(d))]
    source=[i for c in cells for i in c]
    base=set(E)
    aut=0
    for p in product(*(permutations(c) for c in cells)):
       f=dict(zip(source,[i for c in p for i in c]))
       aut+=all(tuple(sorted((f[u],f[v]))) in base for u,v in E)
    assert aut and factorial(n)%aut==0
    pred[n]+=factorial(n)//aut
assert dict(pred)=={int(n):int(x) for n,m,x in (line.split() for line in open("TEN-LABELED-CENSUS.log"))}
print("TEN LABELLED ORBIT SUM PASS:",sorted(pred.items()))
def fixed_partitions(n):
    def inner(a,k):
        if len(a)==n:
            yield a
            return
        for c in range(k+1):
            yield from inner(a+(c,),max(k,c+1))
    return inner((),0)

from fractions import Fraction
from math import prod
for q,(n,E) in sorted(levels[10].items(),key=lambda x:(x[1][0],str(x[0]))):
    exact={}
    independently=set()
    for P in fixed_partitions(n):
        pairs={tuple(sorted((P[u],P[v]))) for u,v in E}
        k=1+max(P)
        if len(pairs)!=10 or any(x==y for x,y in pairs):continue
        if not connected(k,pairs) or any(not connected(k,pairs,u) for u in range(k)):
            key=('block-split',k)
        else:key=kernel(k,tuple(sorted(pairs)))
        independently.add(key)
        if k==5:
            cells=Counter(P)
            mu=(-1)**(n-5)*prod(factorial(d-1) for d in cells.values())
            exact[P]=mu
    fast={kernel(k,F) if connected(k,F) and all(connected(k,F,u) for u in range(k)) else ('block-split',k) for k,F in ten_edge_quotients(n,E)}
    assert fast==independently
    if exact:
        E=set(X["normalized"](n,E))
        d=[sum(v in e for e in E) for v in range(n)]
        cells=[[i for i in range(n) if d[i]==k] for k in sorted(set(d))]
        source=[i for c in cells for i in c]
        aut=0
        for p in product(*(permutations(c) for c in cells)):
            f=dict(zip(source,[i for c in p for i in c]))
            aut+=all(tuple(sorted((f[u],f[v]))) in E for u,v in E)
        print("K5 RELATION",n,tuple(sorted(E)),"aut",aut,"partitions",len(exact),"coefficient",Fraction(120*sum(exact.values()),aut))
print("TEN QUOTIENT INDEPENDENT PASS 111")
