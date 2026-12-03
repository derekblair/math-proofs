from collections import Counter
from math import comb
for p in [3,5,7,11]:
    full=(1<<p)-1
    def shift(mask,k):return ((mask<<k)|(mask>>(p-k)))&full
    pc=[i.bit_count() for i in range(full+1)]
    ps=[]
    for i in range(full+1):
        ps.append([j for j in range(p) if i>>j&1])
    by=[[] for _ in range(p+1)]
    for x in range(1,full):by[pc[x]].append(x)
    ap={}
    for d in range(1,(p+1)//2):
        for start in range(p):
            m=0
            for l in range(1,p):
                m|=1<<((start+(l-1)*d)%p)
                if 2<=l<=p-2:
                    assert m not in ap or ap[m]==d
                    ap[m]=d
    count=Counter()
    for A in range(1,full):
        for l in range(1,p+1-pc[A]):
            for B in by[l]:
                total=0
                for a in ps[A]:
                    total|=shift(B,a)
                C=full^total
                if not C or pc[A]+l+pc[C]!=p+1:continue
                singleton=min(pc[A],l,pc[C])==1
                if not singleton:assert ap[A]==ap[B]==ap[C]
                count["singleton" if singleton else "all-progressions"]+=1
    assert count['singleton']==3*p*((1<<p)-2)-3*p*p
    assert count['all-progressions']==(p*p*(p-1)//2)*comb(p-3,2)
    print(p,dict(count),"total",sum(count.values()))
