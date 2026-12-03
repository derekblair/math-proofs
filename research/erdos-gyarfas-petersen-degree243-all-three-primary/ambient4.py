"""Exact handling of one remaining local voltage, with incomplete subchart certificates."""
from pathlib import Path
from itertools import product
from collections import deque
import gzip,json

def verify_ambient(L, n, api):
    tags,lift,balanced_forms,dot_zero_mask,integer,check_cycle,normalized_voltages = api
    D=json.loads(gzip.decompress(Path(__file__).with_name('ambient4.json.gz').read_bytes()))
    E,k=tags(L,n)
    assert k==10
    A={}
    for a,b,w,i in E:
        assert w==1 and (a,b)not in A and (b,a)not in A
        A[a,b]=(i,1)
        A[b,a]=(i,-1)
    def subchart(P):
        U=sorted({a for p in P for a in (p[0],p[-1])})
        assert len(U)==6 and len(P)==9
        Q=[];inter=set();ed=set()
        for p in P:
            assert len(p)>=2 and len(set(p))==len(p)
            assert not (set(p[1:-1]) & (inter|set(U)))
            inter.update(p[1:-1])
            for a,b in zip(p,p[1:]):
                assert (a,b)in A and (a,b) not in ed and (b,a) not in ed
                ed.add((a,b))
            Q.append((U.index(p[0]),U.index(p[-1]),len(p)-1))
        C,r=tags(Q,6)
        assert r==4
        paths=[]
        G=[[]for _ in U]
        for a,b,w,j in C:
            W=[0]*k
            p=P[len(paths)]
            for x,y in zip(p,p[1:]):
                h,s=A[x,y]
                if h>=0:W[h]=(W[h]+s)%3
            if j<0:
                G[a].append((b,tuple(W)))
                G[b].append((a,tuple(-x%3 for x in W)))
            paths.append(tuple(W))
        F=[]
        for h,(a,b,w,j) in enumerate(C):
            if j<0:continue
            tree=deque([(b,paths[h],-1)])
            while tree:
                x,u,p=tree.popleft()
                if x==a:
                    F.append(u)
                    break
                for y,v in G[x]:
                    if y!=p:tree.append((y,tuple((q+t)%3 for q,t in zip(u,v)),x))
        assert len(F)==4
        return C,F
    def partial(B,data):
        bad={None if v is None else tuple(v) for v in data['bad']}
        first=[None,*normalized_voltages(4)]
        assert bad <= set(first)
        supplied={(None if v is None else tuple(v),tuple(w)):(h,C)
                  for v,w,h,C in data['checks']}
        assert len(supplied)==len(data['checks'])
        for v in first:
            if v in bad:continue
            if v is None:
                H,n0,r=B,6,4
            else:
                n0=18;H,r=tags(lift(B,v),n0)
                assert r==10
            cov=0
            for row in balanced_forms(H,n0,r):cov|=dot_zero_mask(row)
            assert cov&1
            missing=((1<<3**r)-1)^cov
            raw=missing.to_bytes((missing.bit_length()+7)//8,'little')
            for p,byte in enumerate(raw):
                while byte:
                    digit=byte&-byte
                    c=8*p+digit.bit_length()-1
                    byte^=digit
                    w=tuple(c//3**i%3 for i in range(r))
                    if next((x for x in w if x),0)!=1:continue
                    h,J=supplied.pop((v,w))
                    check_cycle(lift(H,w),h,J)
        assert not supplied
        return bad
    cores=[]
    for T in D['cores']:
        B,F=subchart(T['paths'])
        cores.append((F,partial(B,T)))
    assert len(cores)==3
    actual={}
    def norm(v):
        q=next((a for a in v if a),0)
        return tuple(q*x%3 for x in v) if q else None
    for v in (None,*normalized_voltages(k)):
        z=(0,)*k if v is None else v
        if all(norm([sum(a*b for a,b in zip(row,z))%3 for row in F]) in bad
               for F,bad in cores):
            actual[z]=None
    supplied={tuple(v):w for v,w in D['remaining']}
    assert len(supplied)==len(D['remaining'])==9 and set(supplied)==set(actual)
    for v,cycles in supplied.items():
        F=compress_ordinary(lift(E,v),3*n)
        G,r=tags(F,54)
        assert r==28
        rows=[certified_row(G,cycle,r)for cycle in cycles]
        assert binary_cover(rows)
    print('last rank-four state: 9 ambient cases,',sum(map(len,supplied.values())),'literal final circuits',flush=True)

def compress_ordinary(E,n):
    W=[[]for _ in range(n)]
    for a,b,w in E:
        assert w==1
        W[a].append(b);W[b].append(a)
    V=sorted(i for i,g in enumerate(W)if len(g)==3)
    idx={x:j for j,x in enumerate(V)}
    R=[]
    for a in V:
        for b in W[a]:
            u,v=a,b;L=1
            use={u,v}
            while v not in idx:
                assert len(W[v])==2
                u,v=v,next(w for w in W[v]if w!=u)
                assert v not in use
                use.add(v);L+=1
            if a<v:R.append((idx[a],idx[v],L))
    assert len(V)==54 and len(R)==81
    return sorted(R)

def certified_row(E,I,r):
    assert len(I)>=2 and len(set(I))==len(I) and all(0<=i<len(E)for i in I)
    for o in E[I[0]][:2]:
        v=o
        W=[0]*r
        used=set();L=0
        for i in I:
            a,b,w,k=E[i]
            if v in used or v not in (a,b):break
            used.add(v)
            s=1 if v==a else -1
            v=b if s==1 else a
            if k>=0:W[k]=(W[k]+s)%3
            L+=w
        else:
            if v==o:
                assert L>=4 and L&(L-1)==0
                return tuple(W)
    raise AssertionError('not a dyadic circuit')

def binary_cover(rows):
    def canonical(a):
        t=next((x for x in a if x),0)
        return tuple(t*x%3 for x in a)
    rows=sorted({canonical(a)for a in rows},key=lambda w:(sum(bool(x)for x in w),w))
    if not any(rows[0]):return True
    B=[]
    def express(a):
        t=list(a);s=[0]*len(B)
        for j,w,v in sorted(B):
            k=t[j]
            if k:
                t=[(x-k*y)%3 for x,y in zip(t,w)]
                for i,q in enumerate(v):s[i]=(s[i]+q*k)%3
        return t,s
    for a in rows:
        t,s=express(a)
        j=next((i for i,x in enumerate(t)if x),None)
        if j is not None:
            q=t[j]
            B.append((j,[q*x%3 for x in t],[(-q*x)%3 for x in s]+[q]))
    share=[[]for _ in B]
    ends=[[]for _ in B]
    for j,a in enumerate(rows):
        _,v=express(a)
        z=max(i for i,k in enumerate(v)if k)
        ends[z].append(j)
        for i,k in enumerate(v):
            if k:share[i].append((j,k))
    vals=[0]*len(rows)
    def chase(i):
        if i==len(B):return False
        for a in ((1,)if i==0 else (1,2)):
            for j,k in share[i]:vals[j]=(vals[j]+a*k)%3
            ok=not all(vals[j]for j in ends[i]) or chase(i+1)
            for j,k in share[i]:vals[j]=(vals[j]-a*k)%3
            if not ok:return False
        return True
    return chase(0)
