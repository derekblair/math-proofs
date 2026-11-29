"""Fixed-flow prescribed-label tests for loopless cubic graphs, no dependencies."""
from itertools import combinations,product
from collections import Counter

def xor(vs):
    z=0
    for x in vs:z^=x
    return z

def dot(a,b):return (a&b).bit_count()&1

def eliminate(rows,n):
    """Return one solution and homogeneous basis, or (None, []) if inconsistent."""
    R={}
    for v,b in rows:
        while v:
            p=v.bit_length()-1
            if p not in R:R[p]=(v,b);break
            w,c=R[p];v^=w;b^=c
        else:
            if b:return None,[]
    def fill(z,hom):
        for p,(v,b) in sorted(R.items()):
            z|=(dot(z,v)^(0 if hom else b))<<p
        return z
    return fill(0,False),[fill(1<<i,True)for i in range(n)if i not in R]

def prep(E,S,phi):
    V=sorted(set(sum(E,())))
    inc={u:[e for e,t in enumerate(E)if u in t]for u in V}
    assert all(len(r)==3 and xor(phi[e]for e in r)==0 for r in inc.values())
    assert all(1<=p<8 for p in phi)
    assert all(len(set(r)&S)in (0,2)for r in inc.values())
    H=[e for e in range(len(E))if e not in S]
    b={u:next(e for e in row if e not in S)for u,row in inc.items()if len(set(row)&S)==2}
    d=[xor(phi[next(e for e in inc[u]if e!=i)]for u in edge)for i,edge in enumerate(E)]
    return V,inc,H,b,d

def certify(E,S,phi,labels=None):
    V,inc,H,b,d=prep(E,S,phi)
    if labels is None:labels={}
    assert all(labels.get(u,0)==labels.get(v,0)for e,(u,v)in enumerate(E)if e in S)
    fixed={u:phi[e]^labels.get(u,0)for u,e in b.items()}
    idx={u:i for i,u in enumerate(V)if u not in b}
    # Use a compact renumbering of the free vertex translations.
    idx={u:i for i,u in enumerate(idx)}
    C=[]
    for e in H:
        q=d[e];v=0
        for u in E[e]:
            if u in b:q^=fixed[u]
            else:v|=1<<(3*idx[u])
        for h in range(1,8):
            if not dot(h,phi[e]):
                C.append((h*v,dot(q,h)))
    x,_=eliminate(C,3*len(idx))
    t=None if x is None else [fixed[u] if u in b else (x>>(3*idx[u]))&7 for u in V]
    if t is not None:
        Z=dict(zip(V,t))
        assert all(Z[u]^Z[v]^d[i] in (0,phi[i])for i,(u,v)in enumerate(E))
    # Independent dual: 3 bits per physical remaining edge, conservation only at interior.
    ed={e:i for i,e in enumerate(H)}
    A=[(phi[e]<<(3*ed[e]),0)for e in H]
    for u in V:
        if u in b:continue
        for k in range(3):A.append((sum(1<<(3*ed[e]+k)for e in inc[u]),0))
    _,B=eliminate(A,3*len(H))
    ns={u:next(h for h in range(1,8)if all(not dot(h,phi[i])for i in inc[u]))for u in b}
    def obstruct(z):
        g={e:(z>>(3*ed[e]))&7 for e in H}
        return g if xor(int(g[b[u]]==ns[u])^dot(g[b[u]],labels.get(u,0))for u in b) else None
    obs=next((y for z in B if (y:=obstruct(z))is not None),None)
    assert (t is None)==(obs is not None)
    return t,obs

def cycle_basis(E):
    V=sorted(set(sum(E,())))
    A={u:[]for u in V}
    for i,(u,v) in enumerate(E):
        P={u:None};Q=[u]
        for a in Q:
            for b,e in A[a]:
                if b not in P:P[b]=(a,e);Q.append(b)
        if v in P:
            F=[i]
            while v!=u:v,e=P[v];F.append(e)
            yield F
        else:A[u].append((v,i));A[v].append((u,i))

def finite_flows(E):
    B=list(cycle_basis(E))
    for vals in product(range(8),repeat=len(B)):
        out=[0]*len(E)
        for c,x in zip(B,vals):
            for i in c:out[i]^=x
        if all(out):yield out

def run(E,S):
    counts=Counter();controls={}
    for phi in finite_flows(E):
        t,h=certify(E,S,phi)
        counts[t is not None]+=1
        if (t is not None)not in controls:controls[t is not None]=(phi,t,h)
    print('flow totals: passes/fails',counts[True],counts[False])
    print('first successful flow and translations:',controls.get(True))
    print('first obstructed flow and boundary witness:',controls.get(False))

if __name__=='__main__':
    print('K4 with specified triangle')
    run(list(combinations(range(4),2)),{0,1,3})
    print('K3,3 with specified square')
    E=[(i,j)for i in range(3)for j in range(3,6)]
    S={0,1,3,4}
    run(E,S)
    phi=[4,2,6,3,1,2,7,3,4]
    t,obs=certify(E,S,phi)
    assert t is None and obs is not None
    print('concrete target falsifier:',phi,obs)
