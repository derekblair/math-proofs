# Extended abstraction for |U| = 4 (native, Neon review pending). For n (Σ = need, n ≤ cap):
#  c(x,y) >= min(n_x,n_y) - 2 for F-pairs (sharp lemma, outside vertices anywhere: Q or W);
#  triple pigeonhole inside N_out(v) (|N_out(v)| <= cap_v): |N(x) ∩ N(y) ∩ N_out(v)| >= c(x,v) + c(y,v) - cap_v
#  for any pair x,y (adjacent or not) and v ∉ {x,y} an F-partner of both (c(·,v) from the sharp lemma).
# C8 = x1 a1 x2 a2 x3 a3 x4 a4 x1 over all 4 U-vertices with 4 distinct outside connectors; realizer-set lower bounds r
# sorted must satisfy r_(i) >= i (Hall on lower bounds; every connector set is a subset of the pair's common nbhd).
import json, sys, itertools, collections
sys.argv=['x','0','0']; exec(open('qfilter43b.py').read().split("BV={e:")[0])
def bounds(F,m,cap):
    Fs={tuple(sorted(e)) for e in F}; U=range(4)
    c={}
    for x,y in itertools.combinations(U,2):
        if (x,y) in Fs: c[(x,y)]=max(0,min(m[x],m[y])-2)
    r={}
    for x,y in itertools.combinations(U,2):
        best=c.get((x,y),0)
        for v in U:
            if v in (x,y): continue
            k1=tuple(sorted((x,v))); k2=tuple(sorted((y,v)))
            if k1 in c and k2 in c: best=max(best,c[k1]+c[k2]-cap[v])
        r[(x,y)]=best
    return r
def closes(F,m,cap):
    r=bounds(F,m,cap)
    for p in itertools.permutations(range(1,4)):
        order=(0,)+p
        if order[1]>order[3]: continue
        rs=sorted(r[tuple(sorted((order[i],order[(i+1)%4])))] for i in range(4))
        if all(rs[i]>=i+1 for i in range(4)): return order
    return None
d=json.load(open('qfilter43b.json')); QD={n:(q,cq) for n,q,cq in Qs}
BV={e:badvecsF(e) for e in range(12,18)}
res=[]; Fcap={}
for name,F in d['open']:
    q,cq=QD[name]; Fs={tuple(sorted(e)) for e in F}
    GU=[e for e in itertools.combinations(range(4),2) if e not in Fs]
    cap=[10-sum(1 for e in GU if x in e) for x in range(4)]
    vecs=BV[len(cq)][json.dumps(sorted(tuple(x) for x in F))]
    bad=[m for m in vecs if closes(F,m,cap) is None]
    res.append((name,F,len(vecs),bad))
c=collections.Counter('closed' if not b else 'open' for *_,b in res); print(c)
print([ (n,F,b[:3]) for n,F,_,b in res if b][:10])
json.dump(res,open('ext43.json','w'))
