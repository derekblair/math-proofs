from pathlib import Path
from itertools import product
import gzip,json

def dot_zero_mask(v):
    masks=(1,0,0);size=1
    for a in v:
        masks=tuple(masks[i]|(masks[(i-a)%3]<<size)|(masks[(i-2*a)%3]<<(2*size))
                    for i in range(3))
        size*=3
    return masks[0]

def tags(E,n):
    parent=list(range(n))
    j=0
    S=[]
    def root(x):
        while parent[x]!=x:
            x=parent[x]
        return x
    for a,b,w in E:
        x,y=root(a),root(b)
        if x==y:
            S.append((a,b,w,j))
            j+=1
        else:
            parent[x]=y
            S.append((a,b,w,-1))
    assert len({root(i) for i in range(n)})==1
    return S,j

def lift(E,v):
    return [(3*a+s,3*b+(s+(v[j] if j>=0 else 0))%3,w)
            for a,b,w,j in E for s in range(3)]

def balanced_forms(E,other,n,r):
    adj=[[] for _ in range(n)]
    for i,((a,b,w,j),q) in enumerate(zip(E, other, strict=True)):
        adj[a].append((b,w,q,j,1,i))
        adj[b].append((a,w,q,j,-1,i))
    F=set()
    def dfs(start,u,path,previous,first,L,M,voltage):
        for v,w,q,j,sign,e in adj[u]:
            if e==previous:
                continue
            t=L+w
            u2=M+q
            if v==start:
                if len(path)<2 or e<=first or t<4 or t&(t-1) or t!=u2:
                    continue
            elif v<start or v in path:
                continue
            if j>=0:
                voltage[j]=(voltage[j]+sign)%3
            if v==start:
                sign0=next((a for a in voltage if a),0)
                F.add(tuple(sign0*a%3 for a in voltage))
            else:
                dfs(start,v,path|{v},e,e if first<0 else first,t,u2,voltage)
            if j>=0:
                voltage[j]=(voltage[j]-sign)%3
    for b in range(n):
        dfs(b,b,{b},-1,-1,0,0,[0]*r)
    return F

def normalized_voltages(r):
    return (v for v in product(range(3),repeat=r)
            if next((a for a in v if a),0)==1)

def check_cycle(G,L,I):
    assert L>=4 and L&(L-1)==0
    assert len(set(I))==len(I)>=2 and all(0<=i<len(G) for i in I)
    for z in G[I[0]][:2]:
        seen=set()
        u=z
        l=0
        for i in I:
            a,b,w=G[i]
            if u in seen or (u!=a and u!=b):
                break
            seen.add(u)
            u=b if u==a else a
            l+=w
        else:
            if u==z and l==L:
                return
    raise AssertionError('invalid cycle')

def verify_rank4(G,gadget):
    P=gadget['core_paths']
    B=sorted({u for p in P for u in (p[0],p[-1])})
    r=gadget.get('rank',4)
    assert len(P)==3*r-3 and len(B)==2*r-2
    internal=set()
    rev=set()
    E=[]
    for p in P:
        assert len(p)>=2 and len(set(p))==len(p)
        assert all((a,b)in G for a,b in zip(p,p[1:]))
        u=set(p[1:-1])
        assert not u.intersection(B) and not u.intersection(internal)
        internal.update(u)
        for a,b in zip(p,p[1:]):
            assert (a,b)not in rev and (b,a)not in rev
            rev.add((a,b))
        E.append((B.index(p[0]),B.index(p[-1]),len(p)-1))
    return verify_compact(E,len(B),r,gadget['cases'])


def setup(split):
    return [(2*i,2*i+1,4) for i in range(3) for _ in (0,1)] + [(1,2,split),(3,4,8-split)]

A,rank=tags(setup(1),6)
A2,rank2=tags(setup(2),6)
assert rank==rank2==3
root=Path(__file__).resolve().parent
records=json.loads(gzip.decompress((root/'cycles.json.gz').read_bytes()))
R={(tuple(a),tuple(b)):(L,cycle) for a,b,L,cycle in records}
assert len(R)==len(records)==1359
all_lengths={}
for a in product((0,1),repeat=3):
    if not any(a):
        continue
    H,r=tags(lift(A,a),18)
    I,t=tags(lift(A2,a),18)
    assert r==t==7
    assert [h[:2]+h[3:] for h in H]==[h[:2]+h[3:] for h in I]
    cover=0
    for v in balanced_forms(H,[i[2] for i in I],18,7):
        cover |= dot_zero_mask(v)
    assert cover&1
    hits={}
    for b in normalized_voltages(7):
        idx=sum(x*3**j for j,x in enumerate(b))
        if cover>>idx&1:
            continue
        L,W=R.pop((a,b))
        check_cycle(lift(H,b),L,W)
        check_cycle(lift(I,b),L,W)
        hits[L]=hits.get(L,0)+1
        all_lengths[L]=all_lengths.get(L,0)+1
    print(a,sum(hits.values()),sorted(hits.items()),flush=True)
assert not R
print('all seven nonzero first bubble choices; balanced exceptions:',sum(all_lengths.values()),sorted(all_lengths.items()))
