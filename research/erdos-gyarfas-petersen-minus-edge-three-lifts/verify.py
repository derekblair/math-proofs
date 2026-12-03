from itertools import product
from pathlib import Path
import gzip, json
from collections import deque
E=sorted({tuple(sorted((i,(i+1)%5)))for i in range(5)}|{tuple(sorted((i+5,(i+2)%5+5)))for i in range(5)}|{(i,i+5)for i in range(5)})
T={(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,9)}
adj=[set()for _ in range(10)];Tadj=[set()for _ in range(10)]
for a,b in E:adj[a].add(b);adj[b].add(a)
for a,b in T:Tadj[a].add(b);Tadj[b].add(a)
def autos(P=(),left=frozenset(range(10))):
 if not left:
  yield P;return
 i=len(P)
 for k in sorted(left):
  if all((j in adj[i])==(P[j]in adj[k]) for j in range(i)):
   yield from autos(P+(k,),left-{k})
A=list(autos());assert len(A)==120
chords=[e for e in E if e not in T]
def trans(v,p):
 h={}
 for (a,b),c in zip(chords,v):
  h[p[a],p[b]]=c;h[p[b],p[a]]=-c
 V={0:0};todo=deque([0])
 while todo:
  a=todo.popleft()
  for b in Tadj[a]:
   if b not in V:V[b]=V[a]+h.get((a,b),0);todo.append(b)
 return tuple((V[a]+h.get((a,b),0)-V[b])%3 for a,b in chords)
P=set(product(range(3),repeat=6));P.discard((0,)*6);R=[]
while P:
 w=min(P);O={tuple((e*z)%3 for z in trans(w,p))for e in (1,-1)for p in A}
 R.append(w);P-=O

def cover(v):
    lab=dict(zip(chords,v))
    E1=[(3*a+s,3*b+(s+lab.get((a,b),0))%3)
        for a,b in E for s in range(3)]
    p=list(range(30))
    def find(u):
        while p[u]!=u:u=p[u]
        return u
    X={};j=0
    for a,b in E1:
        assert (a,b) not in X and (b,a) not in X
        u,w=find(a),find(b)
        if u==w:k=j;j+=1
        else:p[w]=u;k=-1
        X[a,b]=(k,1)
        X[b,a]=(k,-1)
    assert len({find(a) for a in range(30)})==1 and j==16
    return X

def dot_zero_mask(v):
    masks=(1,0,0);size=1
    for a in v:
        masks=tuple(masks[i]|(masks[(i-a)%3]<<size)|(masks[(i-2*a)%3]<<(2*size))
                    for i in range(3))
        size*=3
    return masks[0]

FULL=(1<<3**16)-1

from functools import lru_cache

def verify_square(E,X):
    h,A,B,P,Q=X
    assert h>=2 and h&(h-1)==0
    assert len(A)==len(B)==2*h and len(set(A+B))==4*h
    assert len(P)>=2 and len(Q)>=2 and len(P)+len(Q)-2==2*h
    assert len(set(P+Q))==len(P+Q)
    assert P[0] in A and Q[0] in A and P[-1] in B and Q[-1] in B
    assert (A.index(P[0])-A.index(Q[0]))%(2*h)==h
    assert (B.index(P[-1])-B.index(Q[-1]))%(2*h)==h
    assert not set(P[1:-1]+Q[1:-1])&set(A+B)
    for w in (A+A[:1],B+B[:1],P,Q):
        assert all((a,b)in E for a,b in zip(w,w[1:]))

def smallLift(v):
    edges=[];n=4
    W=[(0,1,4),(0,1,4),(2,3,4),(2,3,4),(0,2,4),(1,3,4)]
    for a,b,k in W:
        u=a
        for j in range(k):
            t=b if j+1==k else n;n+=int(t!=b)
            edges.append((u,t));u=t
    par=list(range(n));j=0
    def root(u):
        while par[u]!=u:u=par[u]
        return u
    E=set()
    for a,b in edges:
        u,t=root(a),root(b)
        if u!=t:par[u]=t;c=0
        else:c=v[j];j+=1
        for s in range(3):
            u,t=3*a+s,3*b+(s+c)%3
            E.add((u,t));E.add((t,u))
    assert j==3 and n==22
    return E

def route(W,a,b):
    i=W.index(a);p=[a]
    while p[-1]!=b:i=(i+1)%len(W);p.append(W[i])
    return p
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def neg(a):return tuple((-x)%3 for x in a)
@lru_cache(maxsize=18)
def masks(vec):
    V=(1,0,0);s=1
    for a in vec:
        V=tuple(V[i]|V[(i-a)%3]<<s|V[(i-2*a)%3]<<(2*s)for i in range(3))
        s*=3
    return V

def compute_covered(X, embeddings, options):
    def form(W):
        V=[0]*16
        for a,b in zip(W,W[1:]):
            j,s=X[a,b]
            if j>=0:V[j]=(V[j]+s)%3
        return tuple(V)
    U=0
    for A,B,P,Q in embeddings:
        verify_square(X,(4,A,B,P,Q))
        ga=neg(form(A+A[:1]));gb=neg(form(B+B[:1]))
        z=add(add(form(route(A,P[0],Q[0])),form(Q)),
              neg(add(form(route(B,P[-1],Q[-1])),form(P))))
        a,b,d=map(masks,(ga,gb,z))
        missed=FULL
        for i,j,k in ALL_LOCAL-options[len(P)-1]:
            missed &= ~(a[i]&b[j]&d[k])
        U|=missed
    return U

def action_matrices(X, automorphisms):
    tree=[[] for _ in range(30)]
    chords=[None]*16
    for (a,b),(i,s) in X.items():
        if s!=1:continue
        if i<0:tree[a].append(b);tree[b].append(a)
        else:chords[i]=(a,b)
    def path(a,b):
        todo=deque([(a,[a],-1)])
        while todo:
            v,p,t=todo.popleft()
            if v==b:return p
            for w in tree[v]:
                if w!=t:todo.append((w,p+[w],v))
        raise AssertionError('no tree path')
    result=set()
    for p in automorphisms:
        assert sorted(p)==list(range(30))
        assert {(p[a],p[b]) for a,b in X}==set(X)
        rows=[]
        for a,b in chords:
            circuit=[p[u] for u in path(b,a)]
            row=[0]*16
            for x,y in zip(circuit,circuit[1:]+circuit[:1]):
                j,s=X[x,y]
                if j>=0:row[j]=(row[j]+s)%3
            rows.append(tuple(row))
        result.add(tuple(rows))
    return result

def second_cover(X, v):
    G=set()
    for (a,b),(i,s) in X.items():
        if s!=1:continue
        z=v[i] if i>=0 else 0
        for j in range(3):
            u,w=3*a+j,3*b+(j+z)%3
            G.add((u,w));G.add((w,u))
    assert len(G)==270
    return G

def integer(v):
    return sum(x*3**i for i,x in enumerate(v))

def verify_table(tab, options):
    idx=tab['first_index'];X=cover(R[idx])
    U=compute_covered(X, tab['embeddings'], options)
    assert U.bit_count()==tab['first_covered']
    M=FULL^U
    raw=M.to_bytes((M.bit_length()+7)//8,'little')
    remaining={8*i+j for i,d in enumerate(raw)if d for j in range(8) if d>>j&1}
    matrices=action_matrices(X,tab['automorphisms']);counts={}
    residual_count=len(remaining)
    for v,gadget in tab['witnesses']:
        assert len(v)==16 and all(x in range(3) for x in v)
        assert integer(v) in remaining
        G=second_cover(X,v)
        if isinstance(gadget,dict):
            assert 'core' not in counts
            counts['core']=verify_rank4(G,gadget)
        else:
            verify_square(G,gadget)
            counts[gadget[0]]=counts.get(gadget[0],0)+1
        for T in matrices:
            z=tuple(sum(a*b for a,b in zip(r,v))%3 for r in T)
            remaining.discard(integer(z));remaining.discard(integer(neg(z)))
    assert not remaining
    print(idx, R[idx], len(tab['embeddings']), residual_count, len(matrices), counts, flush=True)
    return (residual_count,counts)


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

def balanced_forms(E,n,r):
    adj=[[] for _ in range(n)]
    for i,(a,b,w,j) in enumerate(E):
        adj[a].append((b,w,j,1,i))
        adj[b].append((a,w,j,-1,i))
    F=set()
    def dfs(start,u,path,previous,first,L,voltage):
        for v,w,j,sign,e in adj[u]:
            if e==previous:
                continue
            t=L+w
            if v==start:
                if len(path)<2 or e<=first or t<4 or t&(t-1):
                    continue
            elif v<start or v in path:
                continue
            if j>=0:
                voltage[j]=(voltage[j]+sign)%3
            if v==start:
                sign0=next((a for a in voltage if a),0)
                F.add(tuple(sign0*a%3 for a in voltage))
            else:
                dfs(start,v,path|{v},e,e if first<0 else first,t,voltage)
            if j>=0:
                voltage[j]=(voltage[j]-sign)%3
    for b in range(n):
        dfs(b,b,{b},-1,-1,0,[0]*r)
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

def verify_compact(E,n0,r0,cases):
    A,rank=tags(E,n0)
    assert rank==r0
    supplied={(None if a is None else tuple(a),tuple(b)):(L,C)
              for a,b,L,C in cases}
    assert len(supplied)==len(cases)
    counts={}
    for v in (None,*normalized_voltages(r0)):
        n=n0 if v is None else 3*n0
        H,r=(A,r0) if v is None else tags(lift(A,v),n)
        assert r==r0 if v is None else r==3*r0-2
        cov=0
        for row in balanced_forms(H,n,r):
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
                counts[L]=counts.get(L,0)+1
    assert not supplied
    return counts

ALL_LOCAL=set(product(range(3),repeat=3))
FIRSTS=[v for v in sorted(ALL_LOCAL) if next((x for x in v if x),0)==1]
assert len(FIRSTS)==13
def local(i):
    ell,q=divmod(i,13)
    ell+=1
    A,r=tags([(0,1,4),(0,1,4),(2,3,4),(2,3,4),(0,2,ell),(1,3,8-ell)],4)
    assert r==3
    return ell,FIRSTS[q],lift(A,FIRSTS[q])

def validate_weighted_core(E,C):
    assert len(C)==9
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
    assert set(end)==set(range(6)) and len(set(end.values()))==6
    assert not inner.intersection(end.values())
    return [tuple(row[:3]) for row in C]

def norm_edges(E,p=tuple(range(12))):
    return sorted((min(p[a],p[b]),max(p[a],p[b]),w)for a,b,w in E)


def expand(T,n):
    H=[]
    for a,b,w in T:
        assert w>=1
        u=a
        for _ in range(w-1):
            H.append((u,n))
            u=n;n+=1
        H.append((u,b))
    return H,n

def adjacency(E):
    return {(a,b) for a,b in E}|{(b,a) for a,b in E}

def compact_paths(G,P):
    B=sorted({w for p in P for w in (p[0],p[-1])})
    assert len(P)==9 and len(B)==6
    used=set()
    X=[]
    for p in P:
        assert len(p)>=2 and len(set(p))==len(p)
        assert all((u,v)in G for u,v in zip(p,p[1:]))
        assert not (set(p[1:-1]) & (used|set(B)))
        used.update(p[1:-1])
        X.append((B.index(p[0]),B.index(p[-1]),len(p)-1))
    assert len({tuple(sorted((u,v)))for p in P for u,v in zip(p,p[1:])})==sum(len(p)-1 for p in P)
    return X

D=json.loads(gzip.decompress(Path(__file__).with_name('charts.json.gz').read_bytes()))
G0,n=expand(D['base'],8)
assert n==10 and len(G0)==14
# An explicit Petersen embedding whose unique missing edge recovers the motif.
p=(0,1,2,3,4,5,6,8,7,9)
e0={tuple(sorted((p[a],p[b])))for a,b in G0}
assert e0<=set(E) and set(E)-e0=={(7,9)}
C=verify_compact(D['base'],8,5,D['base_checks'])
assert C=={16:28}
for j,(G,W) in enumerate(D['templates']):
    counts=verify_compact(G,6,4,W)
    assert sum(counts.values())==len(W)
    print('weighted core',j,len(W),counts,flush=True)
assert len(D['templates'])==4
B,r=tags([(a,b,1)for a,b in G0],10)
assert r==5
flows=D['flows']
assert [tuple(r[0])for r in flows]==list(normalized_voltages(5))
graphs=[adjacency([(a,b)for a,b,w in lift(B,v)])for v,*_ in flows]
checked=set()
retired=[]
stats={}
old,N=expand(D['templates'][0][0],6)
for i,(v,kind,*proof) in enumerate(flows):
    G=graphs[i]
    stats[kind]=stats.get(kind,0)+1
    if kind=='square':
        h,W=proof
        verify_square(G,(h,*W))
        assert h==4
    elif kind=='old':
        w,p=proof
        assert tuple(w)==tuple(v) and len(p)==N and len(set(p))==N
        assert all((p[a],p[b])in G for a,b in old)
    elif kind=='compact':
        j,W,p=proof
        assert sorted(p)==list(range(6))
        X=compact_paths(G,W)
        assert norm_edges(X,p)==norm_edges(D['templates'][j][0])
    else:
        assert kind=='iso'
        j,p=proof
        assert sorted(p)==list(range(30))
        assert {(p[a],p[b])for a,b in G}==graphs[j]
        retired.append(j)
        continue
    checked.add(i)
assert all(j in checked for j in retired)
assert stats=={'compact':7,'iso':19,'old':5,'square':90}
print('three lifts of Petersen minus edge:',stats,flush=True)
