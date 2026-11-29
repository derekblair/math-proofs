from collections import Counter
from functools import lru_cache
from component import extensions,signature
from near_origin import cases
from pathlib import Path

@lru_cache(None)
def root(i):return tuple(cases(11)[1][i][0])

def signature_of(i,S):
    base=root(i); W=set(base)
    while True:
        Z=W|{x for x in S if any((x^y).bit_count()==2 for y in W)}
        if W==Z:break
        W=Z
    return len(W),signature(W),tuple(sum((x^y).bit_count()==2 for y in W) for x in base)

expected={(0,8):(25377,35923,3185),(1,8):(10900,15012,1295),(0,6):(31386,67076,297),(1,6):(13518,27006,91)}
def gen(i,p):
    R,total,good=extensions(i,p)
    assert (len(R),total,good)==expected[i,p]
    assert len(set(R))==len(R)
    bins=Counter()
    for S in R:
        k,s,d=signature_of(i,S)
        if p==8:
            tag=('sig',','.join(map(str,s))) if k==5 else ('size',str(k))
            bins[tag]+=1
        else:bins[','.join(map(str,s)),','.join(map(str,d))]+=1
    return bins
if __name__=='__main__':
    a=[];b=[]
    for i in (0,1):
        for (typ,t),n in sorted(gen(i,8).items()):a.append(f'{typ} {i} {t}')
        for (s,d),n in sorted(gen(i,6).items(),key=lambda a:a[1]):b.append(f'{i} {s} {d} {n}')
    assert len(a)==28 and len(b)==26
    Path('cases-p8.txt').write_text('\n'.join(a)+'\n')
    Path('cases-p6.txt').write_text('\n'.join(b)+'\n')
    print(expected)
