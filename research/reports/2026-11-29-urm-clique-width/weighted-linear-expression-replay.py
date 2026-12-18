#!/usr/bin/env python3
"""Build and evaluate the supplied linear clique expression for the lower bound."""
from itertools import combinations, product
from random import Random


def roles(k):
    ty=[(i,i) for i in range(k)]+list(combinations(range(k),2))
    side=[(i,j,d) for i,j in ty for d in (0,1)]
    uneq=[((i,j,0),(i,i,1)) for i,j in ty if i<j]+[((j,j,0),(i,j,1)) for i,j in ty if i<j]
    allr=[((i,j,0),(i,j,1)) for i,j in ty]+[((i,i,0),(i,j,1)) for i,j in ty if i<j]+[((i,j,0),(j,j,1)) for i,j in ty if i<j]
    return side,uneq,allr


def materialize(sizes):
    k=len(sizes)
    side,uneq,allr=roles(k)
    ops=[]
    for v in range(max(sizes,default=0)):
        for a in side:
            i,j,d=a
            if v<sizes[j if d else i]:
                ops.append(('leaf',(a,v),(a,1)))
        for a,b in uneq:
            ops.extend([('join',(a,1),(b,0)),('join',(a,0),(b,1))])
        for a in side:
            ops.append(('relabel',(a,1),(a,0)))
    for a,b in allr:
        ops.append(('join',(a,0),(b,0)))
    return ops,4*(k+k*(k-1)//2)


def evaluate(ops):
    labels={}; edges=set()
    used_labels=set()
    for op,a,b in ops:
        if op=='leaf':
            assert a not in labels
            labels[a]=b
            used_labels.add(b)
        elif op=='relabel':
            labels={v:(b if l==a else l) for v,l in labels.items()}
            used_labels.update([a,b])
        else:
            assert op=='join'
            used_labels.update([a,b])
            edges.update((u,v) for u,x in labels.items() for v,y in labels.items() if x==a and y==b)
    return labels,edges,used_labels


def reference(sizes):
    k=len(sizes)
    side,uneq,allr=roles(k)
    vs={(a,x) for a in side for x in range(sizes[a[1] if a[2] else a[0]])}
    e={((a,x),(b,y)) for a,x in vs for b,y in vs
       if (a,b) in allr or ((a,b) in uneq and x!=y)}
    return vs,e


def unicity(e,matching):
    left=[a for a,b in matching]; right=[b for a,b in matching]
    n=len(matching)
    dp={0:1}
    for a in left:
        nxt={}
        for mask,z in dp.items():
            for j,b in enumerate(right):
                if (a,b) in e and not (mask>>j)&1:
                    d=mask|(1<<j)
                    nxt[d]=min(2,nxt.get(d,0)+z)
        dp=nxt
    return dp.get((1<<n)-1,0)==1


def check(sizes,rng,clique=False):
    n=len(sizes)
    ops,bound=materialize(sizes)
    vs,e,labels=evaluate(ops)
    a,b=reference(sizes)
    assert set(vs)==a and e==b and len(labels)<=bound
    if not clique: return 0
    pairs=list(combinations(range(n),2))
    graph={(i,j,x,y) for i,j in pairs for x in range(sizes[i]) for y in range(sizes[j])
           if rng.randrange(2)}
    opts=[((i,i),[(x,x) for x in range(sizes[i])]) for i in range(n)]
    opts += [((i,j),[(x,y) for ii,jj,x,y in graph if (ii,jj)==(i,j)]) for i,j in pairs]
    positives={(((i,j,0),x),((i,j,1),y)) for (i,j),es in opts for x,y in es}
    hits=0
    for chosen in product(*[es for _,es in opts]):
        m=[(((i,j,0),x),((i,j,1),y)) for ((i,j),_), (x,y) in zip(opts,chosen)]
        if not unicity(e,m): continue
        hits+=1
        lv={a for a,b in m}; rv={b for a,b in m}
        assert all(not unicity(e,m+[(a,b)]) for a,b in e-positives if a not in lv and b not in rv)
    expected=sum(all((i,j,w[i],w[j]) in graph for i,j in pairs)
                 for w in product(*map(range,sizes)))
    assert hits==expected
    return hits


def main():
    rr=Random(312150)
    k=0
    for i in range(1,8):
        for _ in range(30):
            check([rr.randrange(5) for _ in range(i)],rr)
            k+=1
    hits=0
    for _ in range(45):
        hits+=check([rr.randrange(1,4) for _ in range(rr.randrange(2,5))],rr,True)
    print(f'{k+45} generated linear expressions and 45 literal weighted target tests; {hits} distinct clique-equal optimal URMs')


if __name__=='__main__':
    main()
