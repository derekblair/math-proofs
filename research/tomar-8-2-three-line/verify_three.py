"""Standalone data verifier, with no dependence on reconstruction/search code."""
import json
from itertools import combinations,product
from collections import Counter
from copy import deepcopy
from pathlib import Path

def trace_components(A):
    todo=set(range(27));out=[]
    while todo:
        x=min(todo);seens={x};Q=[x]
        for a in Q:
            for b in A[a]-seens:
                seens.add(b);Q.append(b)
        todo-=seens
        out.append(sorted(seens))
    return out

def verify(data):
    rows=data['parallel'];labels=data['labels'];normals=data['lines'];R=data['orthogonal']
    assert len(rows)==len(labels)==13 and len(normals)==len(R)==3
    assert len(set(map(tuple,labels)))==13 and len(set(map(tuple,normals)))==3
    for s in labels+normals:
        assert len(s)==3 and set(s)<={0,1,2} and next(a for a in s if a)!=0
        assert next(a for a in s if a)==1
    P=set(range(27));owner={}
    def checked_parallel(C):
        assert len(C)==9
        assert all(isinstance(t,list) and len(t)==3 and t[0]<t[1]<t[2] for t in C)
        assert Counter(v for B in C for v in B)==Counter(P)
    for p,C in enumerate(rows):
        checked_parallel(C)
        for t in C:
            u=tuple(t)
            assert u not in owner
            owner[u]=p
    assert len(owner)==117
    freqs=Counter(p for t in owner for p in combinations(t,2))
    assert freqs==Counter(combinations(range(27),2))
    dot=lambda a,b:sum(u*v for u,v in zip(a,b,strict=True))%3
    lines=[[i for i,p in enumerate(labels) if dot(p,l)==0] for l in normals]
    assert all(len(L)==4 for L in lines) and len(set.intersection(*map(set,lines)))==1
    ort=[]
    for i,Q in enumerate(R):
        assert len(Q)==9
        A=[owner[t] for t in owner if owner[t] not in lines[i]]
        seen=Counter()
        for C in Q:
            checked_parallel(C)
            B=[tuple(t)for t in C]
            assert sorted(owner[t]for t in B)==sorted(set(range(13))-set(lines[i]))
            seen.update(B)
        assert seen==Counter(t for t in owner if owner[t] not in lines[i])
        ort.append(list(map(lambda C:set(map(tuple,C)),Q)))
    compat=[]
    for O,Q in combinations(ort,2):
        S=Counter(len(A&B)for A,B in product(O,Q))
        assert S=={0:27,1:54}
        compat.append(dict(sorted(S.items())))
    lens=[]
    for L in lines:
        A=[set()for _ in P]
        for C in (rows[u]for u in L):
            for t in C:
                for v,w in combinations(t,2):A[v].add(w);A[w].add(v)
        assert all(len(N)==8 for N in A)
        lens.append(sorted(map(len,trace_components(A))))
    assert lens[0]==[9,9,9]
    return lines,compat,lens

if __name__=='__main__':
    M=json.loads(Path('THREE-WITNESS.json').read_text())
    a,b,c=verify(M)
    print('PASS STS(27): 117 triples in 13 parallel classes; every unordered pair of points occurs once')
    print('PASS three concurrent PG lines',a)
    print('PASS 27 auxiliary classes; three compatibility matrices',b)
    print('PASS geometric graph component orders',c)
    for k in range(5):
        d=deepcopy(M)
        if k==0:d['parallel'][0][0]=d['parallel'][0][1]
        if k==1:d['labels'][0]=d['labels'][1]
        if k==2:d['orthogonal'][2][0]=d['orthogonal'][2][1]
        if k==3:d['lines'][2]=d['lines'][0]
        if k==4:d['orthogonal'][1].reverse();d['orthogonal'][1]=d['orthogonal'][0]
        try:verify(d)
        except (AssertionError,KeyError):continue
        raise AssertionError(('mutation verified unexpectedly',k))
    print('PASS five mutation controls')
