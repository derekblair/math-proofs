"""Replay the literal short-theta packets, using Python's standard library only."""
import json
from itertools import combinations
from pathlib import Path

def adj(n, edges):
    a=[set() for _ in range(n)]
    for i,j in edges:
        assert i<j and j<n and j not in a[i]
        a[i].add(j)
        a[j].add(i)
    return a

def tree_paths(n, E, T, edge_word):
    assert len(T)==n-1 and set(T)<=E
    a=adj(n,T)
    words={0:()}
    todo=[0]
    for v in todo:
        for w in sorted(a[v]):
            if w not in words:
                words[w]=words[v]+edge_word.get((v,w),())
                todo.append(w)
    assert len(words)==n
    return words

def reduce_word(w):
    ans=[]
    for x in w:
        if ans and ans[-1]==-x:
            ans.pop()
        else:
            ans.append(x)
    return tuple(ans)

def det(a):
    # Fraction-free elimination with exact division checked at each step.
    a=[list(row) for row in a]
    sign=last=1
    for i in range(len(a)-1):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:
            return 0
        if i!=j:
            a[i],a[j]=a[j],a[i]
            sign=-sign
        d=a[i][i]
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                v,r=divmod(d*a[j][k]-a[j][i]*a[i][k],last)
                assert r==0
                a[j][k]=v
            a[j][i]=0
        last=d
    return sign*a[-1][-1]

def check(data, m, step, types, expected):
    assert (data['n'],data['step'])==(m,step)
    edge=lambda i,j:tuple(sorted((i,j)))
    n=2*m
    E={edge(i,(i+1)%m) for i in range(m)}
    E|={edge(m+i,m+(i+step)%m) for i in range(m)}
    E|={(i,m+i) for i in range(m)}
    T0=set(map(tuple,data['normal']))
    tree_paths(n,E,T0,{})
    C0=sorted(E-T0)
    edge_word={}
    for k,(v,w) in enumerate(C0,1):
        edge_word[v,w]=(k,)
        edge_word[w,v]=(-k,)
    r=len(C0)
    rows=[]
    for shape,x,y,t,c in data['rows']:
        T=list(map(tuple,t))
        C=list(map(tuple,c))
        assert len(C)==2 and len(set(C))==2 and set(C)<=E-set(T)
        words=tree_paths(n,E,T,edge_word)
        gam=lambda a,b:reduce_word(words[a]+edge_word.get((a,b),())+tuple(-z for z in words[b][::-1]))
        assert [list(gam(*e)) for e in C]==[x,y]
        A=adj(n,T+C)
        leaves=[i for i,z in enumerate(A) if len(z)==1]
        for i in leaves:
            if not A[i]:
                continue
            assert len(A[i])==1
            j=A[i].pop()
            A[j].remove(i)
            if len(A[j])==1:
                leaves.append(j)
        u,v=[i for i,z in enumerate(A) if len(z)==3]
        paths=[]
        for w in A[u]:
            P=[u,w]
            while P[-1] not in (u,v):
                assert len(A[P[-1]])==2
                P.append(next(iter(A[P[-1]]-{P[-2]})))
            assert P[-1]==v
            paths.append(P)
        assert len(paths)==3
        lengths=tuple(sorted(len(P)-1 for P in paths))
        assert shape==['T',*lengths] and lengths in types
        assert any(len(P)-1==lengths[0] and all(edge(a,b) in T for a,b in zip(P,P[1:])) for P in paths)
        a=[x.count(i)-x.count(-i) for i in range(1,r+1)]
        b=[y.count(i)-y.count(-i) for i in range(1,r+1)]
        row=[a[i]*b[j]-a[j]*b[i] for i,j in combinations(range(r),2)]
        # Orient each wedge by its first nonzero coordinate.
        f=next(w for w in row if w)
        rows.append(row if f>0 else [-w for w in row])
    assert len(rows)==r*(r-1)//2 and det(rows)==expected
    print(f'{m}: {len(rows)} literal theta witnesses, unimodular determinant {expected:+d}')

if __name__=='__main__':
    p=json.loads(Path(__file__).with_name('packets.json').read_text())
    check(p['prism'],3,1,{(1,2,3),(1,3,3)},+1)
    check(p['petersen'],5,2,{(2,3,3)},-1)
