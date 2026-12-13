#!/usr/bin/env python3
from collections import Counter,defaultdict
from math import comb
from random import Random
from replay import data

def layer_test(n):
    rng=Random(290+n)
    es,sq,per=data(n);m=1<<(n-1)
    edits=0;ms=[]
    for parity in (0,1):
        S={e for e in es if e[0].bit_count()%2==parity}
        assert len(S)*2==len(es)
        A=set()
        for k in range(n):
            if k%2==parity:continue
            lo=[v for v in range(1<<n) if v.bit_count()==k]
            nbr={v:[v^(1<<j) for j in range(n) if not v>>j&1] for v in lo}
            match={}
            def dfs(v,used):
                for w in nbr[v]:
                    if w in used:continue
                    used.add(w)
                    if w not in match or dfs(match[w],used):
                        match[w]=v
                        return True
                return False
            for v in lo:dfs(v,set())
            assert len(match)==min(comb(n,k),comb(n,k+1))
            A|={(v,(v^w).bit_length()-1) for w,v in match.items()}
        G=S|A
        assert not any(set(z)<=G for z in sq)
        ms.append(len(A))
        for _ in range(20):
            R={e for e in S if rng.randrange(13)==0}
            G=S-R
            A=set()
            pool=list(set(es)-S);rng.shuffle(pool)
            for e in pool:
                if not any(all(z in G or z==e for z in s) for s in per[e]):
                    G.add(e);A.add(e)
            assert not any(set(s)<=G for s in sq)
            degrees=Counter(v for x,i in A for v in (x,x^(1<<i)))
            charge=sum(k*(k-1)//2 for k in degrees.values())
            assert charge<=len(R)*(n-1)
            assert (2*len(A)**2-(1<<n)*len(A))<=(1<<n)*charge
            edits+=1
    return edits,ms

if __name__=='__main__':
    ct=0
    for n in range(2,12):
        edits,ms=layer_test(n);ct+=edits
        print(n,'maximum matching extensions in the two layer parities',ms)
    print('independent literal edit/charge controls:',ct)
