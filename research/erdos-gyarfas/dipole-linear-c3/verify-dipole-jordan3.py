"""Independent exact check for the regular 3-dimensional F3[C3] module."""
from itertools import combinations
from pathlib import Path
import sys

P=3
def zero(d):return (0,)*d
def add(x,y):return tuple((a+b)%P for a,b in zip(x,y))
def neg(x):return tuple((-a)%P for a in x)
def smul(c,x):return tuple(c*a%P for a in x)
def sub(x,y):return add(x,neg(y))
def restrict(rows,h):
    for i,row in enumerate(rows):
        if row is not None and h[i]:h=sub(h,smul(h[i],row))
    i=next((k for k,c in enumerate(h) if c),None)
    if i is None:return rows
    f=smul(pow(h[i],-1,P),h)
    new=[None if row is None else sub(row,smul(row[i],f)) for row in rows]
    assert new[i] is None
    new[i]=f
    return tuple(new)
def apply_action(form,e):
    for _ in range(e):
        x,y,z=form
        form=(add(x,y),add(y,z),z)
    return form
def verify(file):
    roots={};nodes={}
    for line in Path(file).read_text().splitlines():
        tag,*items=line.split()
        data=list(map(int,items))
        if tag=="root":
            n,q,i=data;assert q not in roots
            roots[q]=n,i
        elif tag=="parallel":
            i,a,b=data
            assert i not in nodes and 0<=b<a<3
            nodes[i]=((),{(a,b):None})
        else:
            assert tag=="node"
            i,m,*rest=data
            assert i not in nodes and (len(rest)-m)%3==0
            triples=list(zip(*[iter(rest[m:])]*3))
            links={(i,j):k for i,j,k in triples}
            assert len(links)==len(triples)
            nodes[i]=rest[:m],links
    n=roots[0][0]
    assert n==2
    r=2;d=3*r
    assert set(roots)==set(range(3**r)) and all(x[0]==n for x in roots.values())
    seen=set()
    for q,(_,rid) in sorted(roots.items()):
        b=[q//3**j%3 for j in range(r)]
        first=next((i for i,x in enumerate(b) if x),None)
        rows=(None,)*d
        if first is not None:
            for t in (3*first,3*first+1):
                rows=restrict(rows,tuple(int(j==t) for j in range(d)))
        def verify_node(i,rows):
            item=q,i,rows
            if item in seen:return
            seen.add(item)
            walk,links=nodes[i]
            def coef(i):
                if rows[i] is None:return tuple(int(j==i) for j in range(d))
                return tuple((-k)%P if rows[j] is None else 0 for j,k in enumerate(rows[i]))
            x0=(zero(d),)*3
            def step(state,k):
                v,e,f=state
                assert 0<=k<3
                if k:
                    j=k-1;a=tuple(coef(3*j+t) for t in range(3))
                    if v==1:e=(e-b[j])%P
                    a=apply_action(a,e)
                    f=tuple((add if v==0 else sub)(x,y) for x,y in zip(f,a))
                    if v==0:e=(e+b[j])%P
                return 1-v,e,f
            if not walk:
                ((a,b1),)=links
                assert step((0,0,x0),a)==step((0,0,x0),b1)
                return
            assert walk[0] in (0,1) and len(walk)-1 in (4,8,16,32)
            states=[(walk[0],0,x0)]
            for label in walk[1:]:states.append(step(states[-1],label))
            assert states[0]==states[-1],(n,q,i,'closure')
            actual={}
            for h,j in combinations(range(len(states)-1),2):
                u,e,f=states[h];v,g,t=states[j]
                if (u,e)!=(v,g):continue
                r2=rows
                for x,y in zip(f,t):r2=restrict(r2,sub(x,y))
                assert r2!=rows and (j,h) in links,(n,q,i,'collision')
                actual[j,h]=r2
            assert actual.keys()==links.keys()
            for key,R in actual.items():verify_node(links[key],R)
        verify_node(rid,rows)
    assert {i for q,i,r in seen}==set(nodes)
    print('characteristic 3 base',n,'quotients',len(roots),'certificate nodes',len(nodes),'verified subspaces',len(seen))
for name in sys.argv[1:] or ('certificate-3.txt',):verify(name)
