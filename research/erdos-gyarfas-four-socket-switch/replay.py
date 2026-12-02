#!/usr/bin/env python3
from collections import Counter
from itertools import combinations
from graph import edge, drop, forget, cycle, connected, cover, cycle_counts

def path(G,x,y,n,prefix):
    labels=[x]+[f'{prefix}/{i}' for i in range(1,n)]+[y]
    for u,v in zip(labels,labels[1:]): edge(G,u,v)
    return labels

def exact_cycles(G,n):
    out=[]; idx={v:i for i,v in enumerate(G)}
    for s in G:
        def go(P,seen):
            u=P[-1]
            if len(P)==n:
                if s in G[u] and idx[P[1]]<idx[P[-1]]: out.append(P)
            else:
                for v in G[u]-seen:
                    if idx[v]>idx[s]: go(P+[v],seen|{v})
        go([s],{s})
    return out

def rooted(H,a,b):
    G={v:set(ns) for v,ns in H.items()}
    edge(G,'root',a); edge(G,'root',b)
    return G

def connected_after_remove(G,v):
    H={u:set(ns)-{v} for u,ns in G.items() if u!=v}
    return connected(H)

def is_biconnected(G):
    return connected(G) and all(connected_after_remove(G,v) for v in G)

def reserve_and_graft(H,ports,R,stage):
    H={v:set(ns) for v,ns in H.items()}
    ports=set(ports)
    assert is_biconnected(H)
    assert all(len(ns) in (2,3) for ns in H.values())
    deficit=[v for v,ns in H.items() if len(ns)==2 and v not in ports]
    assert len(deficit)!=1
    index=0
    while deficit:
        L=3 if len(deficit)%2 else 2
        taps,deficit=deficit[:L],deficit[L:]
        r={v:set(ns) for v,ns in R.items()}
        p=next(iter(r)); q=sorted(r[p])[0]
        if L==2:
            end=[p,q]; drop(r,p,q)
        else:
            end=sorted(r[p]); forget(r,p)
        assert is_biconnected(r)
        tag=lambda v:(stage,index,v)
        for u,ns in r.items():
            for v in ns: edge(H,tag(u),tag(v))
        for u,v in zip(taps,end): edge(H,u,tag(v))
        index+=1
    assert all(len(ns)==(2 if v in ports else 3) for v,ns in H.items())
    return H

def select_and_switch(H,a,b,requested):
    X,Y=H[a],H[b]
    assert len(X)==len(Y)==2 and not (X&Y) and b not in X
    assert all(len(H[x]&Y)<=1 for x in X)
    assert all(len(H[y]&X)<=1 for y in Y)
    x1,x2=sorted(X);y1,y2=sorted(Y)
    legal=[[(x1,y1),(x2,y2)],[(x1,y2),(x2,y1)]]
    legal=[P for P in legal if all(y not in H[x] for x,y in P)]
    assert legal and set(map(frozenset,requested)) in [set(map(frozenset,P)) for P in legal]
    K={v:set(ns) for v,ns in H.items()}
    forget(K,a);forget(K,b)
    M=set(map(frozenset,requested))
    for x,y in requested: edge(K,x,y)
    Y=set(Y)
    def classify(P):
        U=[frozenset([u,v]) for u,v in zip(P,P[1:]+P[:1])]
        inds=[i for i,E in enumerate(U) if E in M]
        assert inds and len(inds)<=2
        if len(inds)==1:
            assert len(P)-1+2==len(P)+1
            return 'one'
        j,k=inds
        endpoints=[(P[j+1],P[k]),(P[(k+1)%len(P)],P[j])]
        counts=[int(u in X)+int(v in X) for u,v in endpoints]
        return 'cross' if counts==[1,1] else 'local'
    return K,classify

def controls():
    R=cover()
    for case,routes in [
        ('one',[('x1','y1',7),('x2','y2',2)]),
        ('cross',[('x1','y2',3),('x2','y1',3)])
    ]:
        H={}
        for i,(x,y,n) in enumerate(routes):
            path(H,x,y,n,f'p{i}')
        for x in ['x1','x2']: edge(H,'a',x)
        for y in ['y1','y2']: edge(H,'b',y)
        assert 4 not in cycle_counts(rooted(H,'a','b'),8) and 8 not in cycle_counts(rooted(H,'a','b'),8)
        H=reserve_and_graft(H,['a','b'],R,case)
        G=rooted(H,'a','b')
        assert is_biconnected(H)
        assert not ({4,8}&cycle_counts(G,8).keys())
        K,cl=select_and_switch(H,'a','b',[('x1','y1'),('x2','y2')])
        assert len(K)==len(H)-2 and all(len(r)==3 for r in K.values())
        C=Counter(cl(P) for P in exact_cycles(K,8))
        assert C=={case:1}, C
        print(f'{case}: actual biconnected two-defect tile n={len(H)}, rooted no C4/C8, smaller cubic switch C8 witness {dict(C)}')
    A={}; edge(A,'x1','x2')
    path(A,'x1','x2',2,'short')  # the middle vertex is the exterior port.
    long=path(A,'x1','x2',5,'long')
    a='short/1';u=long[2]
    B={}; cycle(B,['b','y1','b2','v','b4','b5','y2'])
    B=reserve_and_graft(B,['b','v'],R,'right')
    A=reserve_and_graft(A,[a,u],R,'left')
    assert is_biconnected(A) and is_biconnected(B)
    Cmid={};cycle(Cmid,[f'm{i}' for i in range(7)])
    Cmid=reserve_and_graft(Cmid,['m0','m3'],R,'middle')
    assert is_biconnected(Cmid)
    H=A|B|Cmid; edge(H,u,'m0');edge(H,'m3','v')
    G=rooted(H,a,'b')
    assert not ({4,8}&cycle_counts(G,8).keys())
    K,cl=select_and_switch(H,a,'b',[('x1','y1'),('x2','y2')])
    assert len(K)==len(H)-2 and all(len(r)==3 for r in K.values())
    C=Counter(cl(P) for P in exact_cycles(K,8))
    assert C and set(C)=={'local'}, C
    print(f'local: actual bridge-only two-defect shore n={len(H)}, three biconnected tiles, rooted no C4/C8; switch C8 witnesses {dict(C)}')
    print('  disjoint actual rooted cycles C3 and C7 in the two distinct endpoint tiles')

def rounded(total,w,q):
    xs=[(total*t)//q for t in w]
    for i,num in enumerate(w):
        if sum(xs)==total: break
        if total*num%q: xs[i]+=1
    assert sum(xs)==total
    return xs

def arithmetic():
    trials=0
    for r in range(2,11):
        q=2*r+1; w=[1]*(r-1)+[q-r+1]
        D=1 << (8*q*q).bit_length()
        assert D>8*q*q
        a=rounded(D,w,q)
        b=rounded(2*D-2,w,q)
        assert min(a)>=2 and all(y>x for x,y in zip(a,b))
        powers=[1<<k for k in range(2,(4*D).bit_length())]
        for k in range(1,r):
            for ix in combinations(range(r),k):
                lo=sum(a[i] for i in ix);hi=sum(b[i] for i in ix)
                assert any(lo<=P-1<P+1<=hi for P in powers)
                trials+=1
        lo,hi=sum(a),sum(b)
        assert (lo,hi)==(D,2*D-2)
        assert not any(lo<=P-1<=hi for P in powers)
        assert all(any(2*(lo-1)+t<=P<=2*(hi-1)+t for P in powers) for t in (0,1,2))
    print(f'{trials} proper-subset interval controls across r=2..10; all full sums avoid dyadic predecessors')

if __name__=='__main__':
    controls()
    arithmetic()
