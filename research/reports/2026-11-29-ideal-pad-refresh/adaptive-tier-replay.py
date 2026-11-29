#!/usr/bin/env python3
"""Tiny exact ideal-model examples. This is not encryption software."""
from collections import Counter,defaultdict
from itertools import combinations,product


def msg(p,m,pads,secret):
    all_values=pads+secret
    assert len(all_values)<=p
    return tuple(sum(a*pow(x,j,p) for x,a in enumerate(all_values))%p
                 for j in range(m))


def exact_adaptive(p=5,n=3,b=2):
    signatures=defaultdict(Counter)
    for s in range(p):
        for K in product(range(p),repeat=n):
            X=msg(p,n-b,K,(s,))
            i=X[0]%n
            avail=[j for j in range(n) if j!=i]
            j=avail[(K[i]+X[0])%len(avail)]
            trace=X,((i,K[i]),(j,K[j]))
            signatures[s][trace]+=1
    assert all(t==signatures[0] for t in signatures.values())
    return sum(map(sum,(c.values() for c in signatures.values())))


def exact_multitier(p=5):
    n=2;m=2
    dis=defaultdict(Counter)
    first={}
    second={}
    for K0 in product(range(p),repeat=n):
        for K1 in product(range(p),repeat=n):
            for s0 in product(range(p),repeat=1):
                X0=msg(p,m,K0,s0)
                for s1 in product(range(p),repeat=2):
                    X=(X0,msg(p,m,K1,s1))
                    dis[s0,s1][X]+=1
                    for i in range(n):
                        view=X,i,K0[i],K1[i]
                        assert first.setdefault(view,s0)==s0
                    view=X,K0,K1
                    assert second.setdefault(view,s1)==s1
    assert all(c==dis[(0,),(0,0)] for c in dis.values())
    return sum(map(sum,(c.values() for c in dis.values())))


def main():
    a,b=exact_adaptive(),exact_multitier()
    print(f'{a} exact adaptive whole-pad transcripts and {b} exact two-tier epoch outcomes')


if __name__=='__main__':main()
