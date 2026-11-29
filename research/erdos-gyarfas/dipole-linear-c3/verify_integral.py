"""Independent integer lattice membership and collision check for the dipole."""
from itertools import combinations
from pathlib import Path
import sys
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

D=6
zero=(0,)*D
unit=tuple(tuple(int(i==j) for i in range(D)) for j in range(D))
def step_canonical(H,v):
    v=list(v)
    for r in reversed(H):
        c=max(i for i,z in enumerate(r) if z)
        assert r[c]>0
        q=v[c]//r[c]
        v=[a-q*b for a,b in zip(v,r)]
    return tuple(v)
def lattice(rows):
    M=Matrix(rows).T
    if not rows:return ()
    H=hermite_normal_form(M)
    return tuple(tuple(int(a) for a in H[:,j]) for j in range(H.cols))
def diff(x,y):return tuple(a-b for a,b in zip(x,y))

def verify(file):
    nodes={};roots={}
    for line in Path(file).read_text().splitlines():
        tag,*args=line.split()
        a=list(map(int,args))
        if tag=='root':
            n,q,i=a;assert n==2 and q not in roots
            roots[q]=i
        elif tag=='parallel':
            i,j,k=a;assert i not in nodes and 0<=k<j<3
            nodes[i]=((),{(j,k):None})
        else:
            assert tag=='node'
            i,m,*a=a
            assert i not in nodes and m in (5,9,17,33) and (len(a)-m)%3==0
            pairs=list(zip(*[iter(a[m:])]*3))
            links={(j,k):t for j,k,t in pairs}
            assert len(links)==len(pairs)
            nodes[i]=(tuple(a[:m]),links)
    assert set(roots)==set(range(9))
    seen={}
    for q,root in sorted(roots.items()):
        d=(q%3,q//3)
        first=next((i for i,e in enumerate(d) if e),None)
        L=() if first is None else lattice([unit[3*first],unit[3*first+1]])
        def verify_node(i,H):
            if (q,i) in seen:
                assert H==seen[q,i]
                return
            seen[q,i]=H
            walk,links=nodes[i]
            def step(x,label):
                assert 0<=label<=2
                side,e,forms=x
                if label:
                    z=label-1
                    sign=1 if side==0 else -1
                    u=(e+sign*d[z])%3
                    index=e if side==0 else u
                    forms=tuple(step_canonical(H,tuple(x+sign*y for x,y in zip(f,unit[z*3+(j-index)%3])))
                                for j,f in enumerate(forms))
                    e=u
                return 1-side,e,forms
            if not walk:
                ((j,k),)=links
                assert step((0,0,(zero,)*3),j)==step((0,0,(zero,)*3),k)
                return
            assert walk[0] in (0,1)
            states=[(walk[0],0,(zero,)*3)]
            for edge in walk[1:]:
                states.append(step(states[-1],edge))
            assert states[0]==states[-1],(q,i,'closure')
            actual={}
            for k,j in combinations(range(len(states)-1),2):
                a,b,x=states[k];c,d1,y=states[j]
                if (a,b)!=(c,d1):continue
                v=tuple(diff(u,v) for u,v in zip(x,y))
                L=lattice(H+v)
                assert L!=H and (j,k) in links,(q,i,'collision')
                actual[j,k]=L
            assert actual.keys()==links.keys()
            for pair,L in actual.items():verify_node(links[pair],L)
        verify_node(root,L)
    assert {i for q,i in seen}==set(nodes)
    print('integral dipole proof:',len(roots),'quotients,',len(nodes),'lattices')
if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else 'integral-cert.txt')
