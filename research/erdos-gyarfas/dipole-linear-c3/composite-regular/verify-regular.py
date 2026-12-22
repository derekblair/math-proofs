"""Exact HNF verifier for the two stabilizer projections of a permutation cover."""
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import sys

def plus(x,y,sgn=1):return tuple(a+sgn*b for a,b in zip(x,y))
@lru_cache(maxsize=2048)
def _hnf(rows):
    nz=tuple(r for r in rows if any(r))
    if not nz:return ()
    d=len(nz[0])
    ts=[i for i in range(d) if any(r[i] for r in nz)]
    H=hermite_normal_form(Matrix([[r[i] for i in ts] for r in nz]).T)
    idx={u:i for i,u in enumerate(ts)}
    return tuple(tuple(int(H[idx[i],j]) if i in idx else 0 for i in range(d)) for j in range(H.cols))
def hnf(rows):return _hnf(tuple(rows))
def reduce_mod(H,x):
    x=list(x)
    for row in reversed(H):
        k=max(i for i,c in enumerate(row) if c)
        assert row[k]>0
        a=x[k]//row[k]
        if a:x=plus(x,row,-a)
    return tuple(x)

def verify(file,Q):
    D=2*Q
    zero=(0,)*D
    unit=tuple(tuple(int(i==j) for i in range(D)) for j in range(D))
    nodes={};roots={}
    for line in Path(file).read_text().splitlines():
        tag,*rest=line.split();a=list(map(int,rest))
        if tag=='root':
            n,q,i=a;assert n==2 and q not in roots
            roots[q]=i
        elif tag=='parallel':
            i,u,v=a;e=0
            assert i not in nodes and 0<=v<u<3 and 0<=e<Q
            nodes[i]=((),(e,u,v))
        else:
            assert tag=='node'
            i,m,*r=a
            assert i not in nodes and m in (5,9,17,33) and (len(r)-m)%3==0
            triples=list(zip(*[iter(r[m:])]*3))
            links={(j,k):t for j,k,t in triples}
            assert len(links)==len(triples)
            nodes[i]=(tuple(r[:m]),links)
    assert set(roots)==set(range(Q*Q))
    seen={}
    for q,root in sorted(roots.items()):
        ex=(q%Q,q//Q)
        k=next((i for i,v in enumerate(ex) if v),None)
        L=()
        def verify_node(i,H):
            if (q,i) in seen:
                assert seen[q,i]==H
                return
            seen[q,i]=H
            walk,links=nodes[i]
            def step(x,label):
                side,e,v=x
                assert 0<=label<3
                if not label:return 1-side,e,v
                j=label-1
                sign=1 if side==0 else -1
                b=ex[j]
                n=(e+sign*b)%Q
                rotate=e if sign==1 else n
                v=tuple(reduce_mod(H,plus(f,unit[Q*j+(k-rotate)%Q],sign)) for k,f in enumerate(v))
                e=n
                return 1-side,e,v
            identity=(zero,)*Q
            if not walk:
                e,u,v=links
                assert e==0
                assert step((0,e,identity),u)==step((0,e,identity),v)
                return
            assert walk[0]==0
            states=[(0,0,identity)]
            for label in walk[1:]:states.append(step(states[-1],label))
            assert states[0]==states[-1], (q,i,'closure')
            actual={}
            for k,j in combinations(range(len(states)-1),2):
                u,e,x=states[k];v,b,y=states[j]
                if (u,e)!=(v,b):continue
                differences=tuple(plus(a,c,-1) for a,c in zip(x,y))
                L=hnf(H+differences)
                assert L!=H and (j,k) in links,(q,i,'collision')
                actual[j,k]=L
            assert actual.keys()==links.keys()
            for pair,L in actual.items():verify_node(links[pair],L)
        verify_node(root,L)
    assert {i for q,i in seen}==set(nodes)
    print("regular C"+str(Q),"certificate:",len(roots),"quotients,",len(nodes),"lattices")

if __name__=='__main__':
    q=int(sys.argv[1])
    assert q in (4,6,8,9)
    verify(sys.argv[2] if len(sys.argv)>2 else f'regular-{q}.cert',q)
