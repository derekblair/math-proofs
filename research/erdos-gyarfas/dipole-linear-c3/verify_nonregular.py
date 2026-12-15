"""Exact HNF verifier for the two stabilizer projections of a permutation cover."""
from itertools import combinations
from pathlib import Path
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import sys

def plus(x,y,sgn=1):return tuple(a+sgn*b for a,b in zip(x,y))
def hnf(rows):
    if not rows:return ()
    H=hermite_normal_form(Matrix(rows).T)
    return tuple(tuple(int(c) for c in H[:,i]) for i in range(H.cols))
def reduce_mod(H,x):
    x=list(x)
    for row in reversed(H):
        k=max(i for i,c in enumerate(row) if c)
        assert row[k]>0
        x=plus(x,row,-(x[k]//row[k]))
    return tuple(x)

def verify(file,affine):
    D=6 if affine else 18
    zero=(0,)*D
    unit=tuple(tuple(int(i==j) for i in range(D)) for j in range(D))
    nodes={};roots={}
    for line in Path(file).read_text().splitlines():
        tag,*rest=line.split();a=list(map(int,rest))
        if tag=='root':
            n,q,i=a;assert n==2 and q not in roots
            roots[q]=i
        elif tag=='parallel':
            if affine:i,u,v=a;e=0
            else:i,e,u,v=a
            assert i not in nodes and 0<=v<u<3 and 0<=e<3
            nodes[i]=((),(e,u,v))
        else:
            assert tag=='node'
            i,m,*r=a
            assert i not in nodes and m in (5,9,17,33) and (len(r)-m)%3==0
            triples=list(zip(*[iter(r[m:])]*3))
            links={(j,k):t for j,k,t in triples}
            assert len(links)==len(triples)
            nodes[i]=(tuple(r[:m]),links)
    assert set(roots)==set(range(9))
    seen={}
    for q,root in sorted(roots.items()):
        ex=(q%3,q//3)
        k=next((i for i,v in enumerate(ex) if v),None)
        if k is None:L=()
        elif affine:L=hnf([unit[3*k],unit[3*k+1]])
        else:L=hnf([unit[6*j+3*k+i] for j in range(3) for i in range(2)])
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
                if affine:
                    # Forward uses R^b v + a; inverse uses R^-b(v-a).
                    if sign==1:
                        v=tuple(plus(v[(k-b)%3],unit[3*j+k]) for k in range(3))
                    else:
                        v=tuple(plus(v[(k+b)%3],unit[3*j+(k+b)%3],-1) for k in range(3))
                    v=tuple(reduce_mod(H,f) for f in v)
                else:
                    # Right Cayley step in cosets with equal-exponent condition.
                    n=(e+sign*b)%3
                    rotate=e if sign==1 else n
                    for k in range(3):v=plus(v,unit[6*k+3*j+(k-rotate)%3],sign)
                    e=n;v=reduce_mod(H,v)
                return 1-side,e,v
            identity=(zero,)*3 if affine else zero
            if not walk:
                e,u,v=links
                assert e==0 or (not affine and q)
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
                differences=tuple(plus(a,c,-1) for a,c in zip(x,y)) if affine else (plus(x,y,-1),)
                L=hnf(H+differences)
                assert L!=H and (j,k) in links,(q,i,'collision')
                actual[j,k]=L
            assert actual.keys()==links.keys()
            for pair,L in actual.items():verify_node(links[pair],L)
        verify_node(root,L)
    assert {i for q,i in seen}==set(nodes)
    print(("affine-action" if affine else "subgroup-in-abelian-kernel"),'certificate:',len(roots),'quotients,',len(nodes),'lattices')

if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else 'cosets-cert.txt',False)
    verify(sys.argv[2] if len(sys.argv)>2 else 'affine-action-cert.txt',True)
