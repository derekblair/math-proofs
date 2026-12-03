from itertools import product
from pathlib import Path
import gzip, json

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

def verify_compact(E,E2,n0,r0,cases):
    A,rank=tags(E,n0)
    A2, rank2 = tags(E2,n0)
    assert rank==rank2==r0
    supplied={(None if a is None else tuple(a),tuple(b)):(L,C)
              for a,b,L,C in cases}
    assert len(supplied)==len(cases)
    counts={}
    for v in (None,*normalized_voltages(r0)):
        n=n0 if v is None else 3*n0
        H,r=(A,r0) if v is None else tags(lift(A,v),n)
        assert r==r0 if v is None else r==3*r0-2
        H2,r2=(A2,r0) if v is None else tags(lift(A2,v),n)
        assert r==r2
        assert [z[:2]+z[3:] for z in H]==[z[:2]+z[3:] for z in H2]
        cov=0
        for row in balanced_forms(H,[z[2] for z in H2],n,r):
            cov|=dot_zero_mask(row)
        assert cov&1
        missing=((1<<3**r)-1)^cov
        raw=missing.to_bytes((missing.bit_length()+7)//8,'little')
        for p,byte in enumerate(raw):
            while byte:
                digit=byte&-byte
                code=8*p+digit.bit_length()-1
                byte^=digit
                w=tuple(code//3**i%3 for i in range(r))
                if next((x for x in w if x),0)!=1:
                    continue
                L,C=supplied.pop((v,w))
                check_cycle(lift(H,w),L,C)
                check_cycle(lift(H2,w),L,C)
                counts[L]=counts.get(L,0)+1
    assert not supplied
    return counts

ALL_LOCAL=set(product(range(3),repeat=3))
FIRSTS=[v for v in sorted(ALL_LOCAL) if next((x for x in v if x),0)==1]
assert len(FIRSTS)==13
def local(q,ell):
    A,r=tags([(0,1,4),(0,1,4),(2,3,4),(2,3,4),(0,2,ell),(1,3,8-ell)],4)
    assert r==3
    return lift(A,FIRSTS[q])

def validate_weighted_core(E,C,r):
    assert len(C)==3*r-3
    use=set()
    inner=set()
    end={}
    def trace(path):
        for u in E[path[0]][:2]:
            v=u;L=0;vertices=[u]
            for j in path:
                x,y,w=E[j]
                if v!=x and v!=y:
                    break
                v=y if v==x else x
                L+=w;vertices.append(v)
            else:
                if u<v and len(vertices)==len(set(vertices)):
                    return u,v,L,vertices
        raise AssertionError('invalid weighted core path')
    for a,b,w,path in C:
        assert path and len(set(path))==len(path)
        assert not use.intersection(path) and all(0<=j<len(E) for j in path)
        use.update(path)
        u,v,L,chain=trace(path)
        assert L==w
        assert a not in end or end[a]==u
        assert b not in end or end[b]==v
        end[a]=u;end[b]=v
        assert not inner.intersection(chain[1:-1])
        inner.update(chain[1:-1])
    assert set(end)==set(range(2*r-2)) and len(set(end.values()))==2*r-2
    assert not inner.intersection(end.values())
    return [tuple(row[:3]) for row in C]

ROOT=Path(__file__).resolve().parent
D=json.loads(gzip.decompress(b''.join((ROOT/f'charts-{i:02}.part').read_bytes() for i in range(4))))
assert [z[0] for z in D]==list(range(1,13))
assert FIRSTS[0]==(0,0,1)
total=0
for i,ell,v,P,C in D:
    assert ell==1 and tuple(v)==FIRSTS[i]
    r=5 if i==10 else 4
    G,G2=local(i,1),local(i,2)
    E=validate_weighted_core(G,P,r)
    P2=[(a,b,sum(G2[j][2] for j in path),path) for a,b,_,path in P]
    E2=validate_weighted_core(G2,P2,r)
    got=verify_compact(E,E2,2*r-2,r,C)
    assert sum(got.values())==len(C)
    total+=len(C)
    print(i,tuple(v),r,len(C),sorted(got.items()),flush=True)
print('verified all twelve non-pure first voltages;',total,'balanced residual cycles',flush=True)
