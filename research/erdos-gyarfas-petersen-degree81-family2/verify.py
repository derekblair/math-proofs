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
        good=((0,0,0),*options) if len(P)==5 else ((0,0,0),)
        for i,j,k in good:U|=a[i]&b[j]&d[k]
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
    for v,gadget in tab["witnesses"]:
        assert len(v)==16 and all(x in range(3) for x in v)
        assert integer(v) in remaining
        verify_square(second_cover(X,v),gadget)
        counts[gadget[0]]=counts.get(gadget[0],0)+1
        for T in matrices:
            z=tuple(sum(a*b for a,b in zip(r,v))%3 for r in T)
            remaining.discard(integer(z));remaining.discard(integer(neg(z)))
    assert not remaining
    print(idx, R[idx], len(tab['embeddings']), residual_count, len(matrices), counts, flush=True)
    return (residual_count,counts)

def witnesses(dirpath, names):
    assert names==[f'{i:02d}.bin.gz' for i in range(15)]
    for name in names:
        records=gzip.decompress((dirpath/name).read_bytes())
        p=0
        while p<len(records):
            code=int.from_bytes(records[p:p+4],'little')
            assert 0<code<3**16
            v=[code//3**i%3 for i in range(16)]
            h,lp=records[p+4:p+6]
            assert h in (4,8) and 2<=lp<=2*h
            p+=6
            a,b,c,d=p+2*h,p+4*h,p+4*h+lp,p+6*h+2
            assert d<=len(records)
            yield v,[h,list(records[p:a]),list(records[a:b]),list(records[b:c]),list(records[c:d])]
            p=d
        assert p==len(records)

ROOT=Path(__file__).resolve().parent
D=json.loads(gzip.decompress((ROOT/'charts.json.gz').read_bytes()))
assert len(R)==13 and D['first_index']==2 and R[2]==(0, 0, 0, 1, 0, 1)
options=[]
for v,w in D['nonzero']:
    verify_square(smallLift(v),w)
    assert w[0]==8
    options.extend((tuple(v),neg(v)))
assert set(options)=={(1,1,0),(2,2,0),(1,2,2),(2,1,1)}
D["witnesses"]=witnesses(ROOT/'witnesses',D['witness_files'])
assert verify_table(D,options)==(583710,{4:40421,8:8696})
