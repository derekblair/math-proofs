"""Independent original-space rank controls for the dynamic metadata audit."""
from collections import Counter
from random import Random
from dynamic_forest import Audit

def rank(A, p):
    # Column images basis; deliberately differs from the cluster's row projection.
    P={}
    for c in zip(*A):
        r=[x%p for x in c]
        while any(r):
            i=next(i for i,v in enumerate(r)if v)
            if i not in P:
                q=pow(r[i],-1,p);P[i]=[q*z%p for z in r];break
            q=r[i];r=[(u-q*v)%p for u,v in zip(r,P[i])]
    return len(P)

def original(T, E, d, p, sites, observed):
    A=[]
    for bank,s in observed:
        row=[0]*(T*d+1)
        if bank<T:
            for j in range(d):row[bank*d+j]=pow(sites[s],j+1,p)
            row[-1]=1
        else:
            u,v=E[bank-T]
            for j in range(d):
                row[u*d+j]=-pow(sites[s],j+1,p)
                row[v*d+j]=pow(sites[s],j+1,p)
        A.append(row)
    return rank(A,p)==rank([r[:-1]for r in A],p)

rng=Random(99214)
profiles=steps=drops=adds=duplicates=up=down=checked_batches=0
for i in range(270):
    T=1+(i%17);d=1+i%4;p=(7,11,13)[i%3];sites=list(range(1,min(p,8)))
    E=[(rng.randrange(v),v) for v in range(1,T) if rng.randrange(4)]
    P=Audit(T,E,d,p,sites);assert P.bad==0
    obs=Counter();prior=True
    for j in range(32):
        ops=[]
        for x in range(1+(j%7==0)*2+(j%11==0)*3):
            if obs and rng.randrange(2):b,s=rng.choice(list(obs));q=-1;drops+=1
            else:b,s=rng.randrange(T+len(E)),rng.randrange(len(sites));q=1;adds+=1;duplicates+=int((b,s)in obs)
            obs[b,s]+=q
            if not obs[b,s]:del obs[b,s]
            ops.append((b,s,q))
        safe=P.update_many(ops)
        assert safe==original(T,E,d,p,sites,obs),(i,T,E,d,ops,obs)
        up+=int(safe and not prior);down+=int(prior and not safe);prior=safe
        steps+=len(ops);checked_batches+=1
    profiles+=1
assert up and down and duplicates
print(profiles,'forests;',checked_batches,'dense rank snapshots;',steps,'edits;',
      adds,'additions;',drops,'deletions;',duplicates,'duplicate insertions;',
      up,'unsafe-to-safe;',down,'safe-to-unsafe',flush=True)

# Auditable expected outcomes: pin unequal constant-normalization
# affine root polynomials across a full equality forest; release an edge
# on their unique path, or remove an extreme direct mark, and test recovery.
def test_big(T,E,name,start,end,cut_edge):
    k=Audit(T,E,2,7,[1,2,3,4,5,6])
    fixed=[(T+i,j,1)for i in range(len(E))for j in (0,1)]
    assert k.update_many(fixed)
    initial=k.last_work
    high=0
    for j in range(35):
        assert not k.update_many([(start,0,1),(start,1,1),(end,0,1),(end,2,1)])
        high=max(high,k.last_work)
        assert k.update_many([(T+cut_edge,1,-1),(T+cut_edge,0,-1)])
        high=max(high,k.last_work)
        assert not k.update_many([(T+cut_edge,0,1),(T+cut_edge,1,1)])
        high=max(high,k.last_work)
        assert k.update_many([(end,2,-1)])
        high=max(high,k.last_work)
        assert k.update_many([(start,0,-1),(start,1,-1),(end,0,-1)])
    assert high<=4*(1+k.height)
    print(name,T,'epochs; height',k.height,'initial recomputations',initial,
          'max recomputations per subsequent batch',high,'175 analytic checks',flush=True)
T=4096
test_big(T,[(v-1,v)for v in range(1,T)],'path',0,T-1,T//2)
test_big(T,[(0,v)for v in range(1,T)],'star',1,T-1,0)
test_big(T,[((v-1)//2,v)for v in range(1,T)],'balanced',0,T-1,T-2)

# Exhaust every (multi)local state for two small nested banks, including
# direct saturation, difference saturation, and duplicate restoration.
P=Audit(2,[(0,1)],2,5,[1,2,3,4]);obs=Counter();n=0
for mask in range(1<<12):
    if mask:
        u=mask&-mask
        q=u.bit_length()-1;b,s=divmod(q,4);change=1 if (b,s)not in obs else -1
        if change>0:obs[b,s]=1
        else:del obs[b,s]
        assert P.update_many([(b,s,change)])==original(2,[(0,1)],2,5,[1,2,3,4],obs)
    n+=1
assert n==4096
print(n,'two-epoch states (Gray toggles)',flush=True)
