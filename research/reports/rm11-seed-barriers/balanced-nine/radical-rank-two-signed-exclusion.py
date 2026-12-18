"""Final check for signed low-sector compatibility and the two residual profiles."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy

R=runpy.run_path(str(Path(__file__).with_name('radical-rank-two-signed-pairs.py')))
O=R['O']
def fwht(u):
    u=list(u); stride=1
    while stride<len(u):
        for j in range(0,len(u),2*stride):
            for i in range(j,j+stride):
                a,b=u[i],u[i+stride];u[i]=a+b;u[i+stride]=a-b
        stride*=2
    return u

def possible_two_low(A):
    for p in range(1,64):
        zeros=[z for z in range(64) if not ((z&p).bit_count()&1)]
        assert all(a^b==zeros[i^j] for i,a in enumerate(zeros) for j,b in enumerate(zeros))
        ones=[z^(p&-p) for z in zeros]
        if any(A[z].bit_count()==1 for z in zeros) or any(not A[z] for z in ones):
            continue
        B=[A[z].bit_count() for z in ones]
        base=[-1 if b%2 else 2 for b in B]
        d=sum(base)-4
        if d<0 or d%6:continue
        fl=[j for j,b in enumerate(B) if b==4]
        if d//6>len(fl):continue
        for Q in combinations(fl,d//6):
            v=base[:]
            for j in Q:v[j]=-4
            w=fwht(v)
            assert w[0]==4
            if all(t in (-12,0,12) for t in w[1:]):return True
    return False

def possible_flat(A):
    w=[a.bit_count() for a in A]
    if 1 in w or w.count(3)!=16:return False
    for j in (1,2,3):
        p2=sum(n==2 and sum(((x&j).bit_count()&1) for x in range(4) if a>>x&1)==1
               for a,n in zip(A,w))
        if 0<=10-p2<=4*w.count(4) and (10-p2)%4==0:return True
    return False

if __name__=='__main__':
    assert not possible_flat([0]*64)
    for i,rows in enumerate(O['ROWS']):
        h,G=O['spectra'](rows)
        order,total,o=O['census'](rows)
        assert (order,total,len(o))==[(576,32946,170),(1920,32850,40)][i]
        counts=Counter()
        for P,n in o:
            A=R['coordinates'](h,P)
            profiles=R['passes'](A)
            if not profiles:counts['signed screen']+=n
            for k in profiles:
                assert k in ((0,6,6),(2,4,6)),(i,P,k)
                if k==(0,6,6):assert not possible_flat(A),(i,P)
                else:assert not possible_two_low(A),(i,P)
                counts[k]+=n
        assert counts==[
            Counter({'signed screen':31908,(0,6,6):390,(2,4,6):648}),
            Counter({'signed screen':32460,(0,6,6):390})][i],counts
        print('excluded',i,total,dict(counts),flush=True)
