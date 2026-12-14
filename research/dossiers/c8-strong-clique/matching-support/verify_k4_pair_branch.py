"""Replay an early-cut contact-domain certificate without search for duals."""
import json
from itertools import combinations
from pathlib import Path
import sys

charts=[list(map(int,x.split(';')[0].split()[2:])) for x in Path(sys.argv[1]).read_text().splitlines()]
def elems(mask,n=8):
    return frozenset(i for i in range(n) if (mask>>i)&1)

def walks(g,i,j,steps,seen):
    if steps==1:return j in g[i]
    return any(walks(g,v,j,steps-1,seen|{v}) for v in g[i]-seen)

def hit(S):
    return all(S & {i,i+1} for i in range(0,8,2))

def check_cycle(g,a,b,code):
    p=[(code>>(4*i))&15 for i in range(8)]
    assert len(set(p))==8 and all(x<10 for x in p)
    g1=[g[i]|({8} if i in a else set())|({9} if i in b else set()) for i in range(8)]+[a,b]
    assert all(y in g1[x] for x,y in zip(p,p[1:]+p[:1]))

plans=json.loads(Path(sys.argv[2]).read_text())
pmap={(row,d): (bank,root,nodes) for row,d,bank,root,nodes in plans}
assert len(pmap)==len(plans)==33
checks=0
for row,rows in enumerate(charts):
    g=[elems(m) for m in rows]
    z=sum(j in g[i] and hit(g[i]|g[j]|{i,j}) for i,j in combinations(range(8),2))
    ob=[{i,j} for i,j in combinations(range(8),2) if walks(g,i,j,6,{i,j})]
    masks=[]
    for m in range(1,256):
        T=elems(m)
        if any(P<=T for P in ob):continue
        R=frozenset(i for i in T if hit(T|g[i]|{i}))
        if R:masks.append((m,T,R,max(len(T),max(len(g[i])+1 for i in T))))
    for delta in range(max(6,max(map(len,g))),11):
        B=23 if delta==6 else 7*delta-21
        E=[delta-len(x) for x in g]
        active=[(i,t,r) for i,t,r,d in masks if d<=delta]
        def stock(X):
            pot=set().union(*(active[i][2] for i in X))
            cap=[E[i] if i in pot else 0 for i in range(8)]
            return z+sum(max(cap[j],cap[j+1],2*any({j,j+1}<=active[i][2] for i in X))
                         for j in range(0,8,2))
        allidx=frozenset(range(len(active)))
        if stock(allidx)<=B:
            assert (row,delta) not in pmap
            continue
        if row==0:
            assert all(g[i]==(({0,2,4,6}-{i})|{i+1}) and g[i+1]=={i} for i in range(0,8,2))
            assert 4*delta-6<=B
            continue
        bank,root,nodes=pmap.pop((row,delta))
        assert bank==[[m,sum(1<<i for i in r)] for m,_,r in active]
        bitset=lambda m:elems(m,len(active))
        assert bitset(nodes[root][0])==allidx and len(nodes)==1+root
        reached={root}
        for n in reversed(range(root+1)):
            assert n in reached
            mask,tag,d=nodes[n]
            assert 0<=mask<1<<len(active)
            ix=bitset(mask)
            if tag=='split':
                k,a,b,ban=d
                assert k in ix and 0<=a<n and 0<=b<n
                ban_set={i for i,_ in ban}
                assert len(ban_set)==len(ban) and ban_set<=ix-{k}
                assert bitset(nodes[a][0])==ix-{k}
                assert bitset(nodes[b][0])==ix-ban_set
                for i,w in ban:
                    check_cycle(g,active[k][1],active[i][1],w)
                reached.update((a,b))
            elif tag=='paired':
                assert stock(ix)<=B
            elif tag in ('dual','charged'):
                W,Z=map(elems,d[:2])
                dc={} if tag=='dual' else {i:(q,w) for i,q,w in d[2]}
                total=z+sum(E[i] for i in W)+sum(E[i] for i in Z)
                for i in ix:
                    _,T,R=active[i]
                    q=max(0,len(R)-len(T&W)-len(T&Z))
                    assert q==dc.get(i,(0,0))[0]
                    if q:check_cycle(g,T,T,dc[i][1])
                    total+=q
                assert dc.keys()<=ix and total<=B
            else:
                assert (tag,row,delta)==('forced',286,6)
                assert all(t==r and len(t)==1 for i in ix for _,t,r in [active[i]])
                roots=sorted(set().union(*(active[i][2] for i in ix)))
                assert all(j in g[i] or walks(g,i,j,5,{i,j}) for i,j in combinations(roots,2))
                assert all(z+sum(E[i] for i in part)<=B
                    for k in range(len(roots)+1) for part in combinations(roots,k)
                    if all(j in g[i] for i,j in combinations(part,2)))
            checks+=1
assert not pmap
print(checks,'early-cover nodes replayed with independent support and cycle checks.')
