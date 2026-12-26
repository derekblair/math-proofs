#!/usr/bin/env python3
"""Exact signed affine automorphisms of one normalized spectral template."""
from collections import Counter,defaultdict
from math import prod,factorial
from pathlib import Path
import os,sys

def aut(points,signs):
    n=len(points)
    code={0:0}
    for j in range(8,n):
        e=points[j]
        relation=(1<<j)^(e<<1)^(1^(e.bit_count()&1))
        code.update({k^relation:v^(signs[j]<0) for k,v in code.items()})
    colors=[0]*n
    while True:
        by=defaultdict(list)
        for w,s in code.items():
            p=tuple(sorted(colors[i] for i in range(n) if w>>i&1))
            by[s,p].append(w)
        keys=[(colors[i],*(sum(w>>i&1 for w in ws) for _,ws in sorted(by.items()))) for i in range(n)]
        d={k:j for j,k in enumerate(sorted(set(keys)))}
        new=[d[k] for k in keys]
        if colors==new:break
        colors=new
    blocks=sorted({tuple(i for i in range(n) if colors[i]==c) for c in colors})
    nperm=prod(factorial(len(v)) for v in blocks)
    print("classes",list(map(len,blocks)),"permutations",nperm)
    words=list(code)
    start=[(w.bit_count()<<1)|code[w] for w in words]
    # Each projected signature is a multiset of signed relation weights
    # carrying the bits on the already paired source/target columns.
    order=[]
    rem=set(range(n))
    prefixes=[start]
    while rem:
        old=prefixes[-1]
        def append(q,c):
            return [v|((w>>c&1)<<q) for v,w in zip(old,words)]
        q=5+len(order)
        j=min(rem,key=lambda i:(colors.count(colors[i]),-len(set(append(q,i))),i))
        prefixes.append(append(q,j))
        order.append(j);rem.remove(j)
    need=[tuple(sorted(v)) for v in prefixes]
    visited=0
    pi=[-1]*n
    def enumerate_maps(depth,used,before):
        nonlocal visited
        visited+=1
        if depth==n:
            yield pi[:]
            return
        k=order[depth]
        for j in range(n):
            if colors[j]!=colors[k] or used>>j&1:continue
            after=[v|((w>>j&1)<<(5+depth)) for v,w in zip(before,words)]
            if tuple(sorted(after))!=need[depth+1]:continue
            pi[k]=j
            yield from enumerate_maps(depth+1,used|1<<j,after)
    a=[(130-sum(g*(-1)**((i&x).bit_count()) for x,g in zip(points,signs)))%3-1 for i in range(128)]
    G=[]
    for pi in enumerate_maps(0,0,start):
        if not all(code.get(sum(1<<pi[i] for i in range(n) if w>>i&1))==v for w,v in code.items()):continue
        t=points[pi[0]]
        columns=[points[pi[j]]^t for j in range(1,8)]
        gamma=signs[pi[0]]
        s=sum((signs[pi[j]]!=gamma)<<(j-1) for j in range(1,8))
        F=tuple(s^sum(((v&x).bit_count()&1)<<j for j,v in enumerate(columns)) for x in range(128))
        assert len(set(F))==128
        assert all(a[F[x]]==gamma*(-1)**((t&x).bit_count())*a[x] for x in range(128))
        G.append(F)
    print("accepted partial maps",visited)
    assert len(set(G))==len(G)
    return G

if __name__=="__main__":
    data=list(map(int,sys.argv[2:]))
    assert len(data)%2==0
    points=[0,1,2,4,8,16,32,64,*data[::2]]
    signs=[1]*8+data[1::2]
    G=aut(points,signs)
    R=[]
    for line in Path(sys.argv[1]).read_text().splitlines():
        if not line.startswith('BUDGET '):continue
        _,_,u,pos,size,*pairs=line.split()
        X=tuple(sorted(int(v.split(':')[0]) for v in pairs))
        assert len(X)==int(size.split('=')[1])
        R.append((X,int(pos.split('=')[1]),int(u.split('=')[1])))
    C=defaultdict(list)
    for X,j,h in R:
        Y=min(tuple(sorted(F[x] for x in X)) for F in G)
        C[Y].append((X,j,h))
    print('automorphisms',len(G),'retained',len(R),'orbits',len(C))
    print('orbit-size histogram',sorted(Counter(map(len,C.values())).items()))
    if os.environ.get("R7_WRITE_REPRESENTATIVES"):
        target=Path(os.environ["R7_WRITE_REPRESENTATIVES"])
        lines=[min(X for X,j,h in C[k]) for k in sorted(C)]
        target.write_text("".join(" ".join(map(str,X))+"\n" for X in lines))
    if len(R)<30:
        for key,rows in sorted(C.items()):print(key,rows)
