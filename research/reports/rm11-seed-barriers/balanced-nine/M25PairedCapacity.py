"""Occupied/empty radical-half spectral moments for positive pin mass."""
from functools import lru_cache
from collections import Counter
from pathlib import Path
from math import gcd
import sys

P={6,-2,-10,-18}
# marginals plus mixed exact identities: Ea - 8*Sa = 0; Ca - 16*Sa = -128*q_a.
@lru_cache(None)
def pair(a,b,k,p,h):
    e=1-2*h
    return tuple(sorted({(c*c,d*d,u*c,(a+e*b)*c,(a-e*b)*d,
                          c*c-8*u*c,(a+e*b)*c-16*u*c,
                          (a+e*b)*c+(a-e*b)*d)
        for c in range(-p,p+1,2) for d in range(-(k-p),k-p+1,2)
        if (a+c+d-2)%4==0 and (b+e*(c-d)-2)%4==0
        for u in (1,-1)
        if u*(a-3*(c+d)) in P and e*u*(b-3*e*(c-d)) in P}))

@lru_cache(None)
def bounds(rows):
    dims=tuple(zip(*rows))
    lo=tuple(map(min,dims)); hi=tuple(map(max,dims))
    gap=tuple(gcd(*(x-L for x in D)) for D,L in zip(dims,lo))
    return lo,hi,gap

@lru_cache(None)
def fold(rows):
    R=tuple(bounds(x) for x in rows)
    return (tuple(map(sum,zip(*(l for l,h,g in R)))),
            tuple(map(sum,zip(*(h for l,h,g in R)))),
            tuple(gcd(*d) for d in zip(*(g for l,h,g in R))))


def scan(root, coverage, only):
    for l in coverage.read_text().splitlines():
        v=l.split()
        if not v[0].isdigit():continue
        r,j,*_=map(int,v[:7])
        if only is not None and (r,j)!=only[:2]:continue
        if r==6 and j==4:continue
        per={}
        for t in v[7:]:
            k,q=map(int,t.split(':'))
            if (only is not None and k!=only[2]) or (r==7 and k<11):continue
            if (r,j,k) in [(6,0,8),(6,0,10),(6,3,10)]:continue
            per.setdefault(k,set()).add(q)
        if not per:continue
        n=1<<r
        x=(root/f'case-{r}-{j}.base').read_text().split()
        assert x[0]=='rep' and len(x)==1+2*n
        F=list(map(int,x[1:1+n]))*(128//n)
        A=list(map(int,x[1+n:]))+[0]*(128-n)
        w=sum(bool(f) for f in F)
        S=sum(a%3!=0 for a in A)
        assert S==8 and (109-w)%3==0
        zeros=[x for x,f in enumerate(F) if not f]
        zhalf=[[0,0] for _ in range(128)]
        for z in range(1,128):
            for x in zeros:zhalf[z][(x&z).bit_count()%2]+=1
        for k,allowed in sorted(per.items()):
            m=(root/f'moment-{r}-{j} base-{k}.log').read_text().splitlines()
            assert m[-1]==f'terminal {len(m)-1}'
            active={}
            for l in m[:-1]:
                _,_,kk,_,q,_,B=l.split();q,B=int(q),int(B)
                assert int(kk)==k
                if q in allowed and 0<=B<=16*k and B%16==0:
                    active.setdefault(B//16,set()).add(q)
            hits=Counter();raw=Counter();reduced=Counter()
            for p,qs in active.items():
                targets=[(q,a,(64*p,64*(k-p),8*p,128*(p-a),128*(k-p-q+a),0,-128*a,128*(k-q)))
                         for q in sorted(qs) for a in range(max(0,q-(k-p)),min(q,p)+1)]
                for z in range(1,128):
                    t=z&-z
                    pairs=[(A[y],A[y^z]) for y in range(128) if not y&t]
                    for h in (0,1):
                        possible=[]
                        zerosOff=zhalf[z][h^1]
                        for q,a,T in targets:
                            raw[q]+=1
                            # There are k-p signed sites with zero phase Walsh
                            # coefficient, including q-a zero-centred corrections.
                            up=zerosOff-(k-p-q+a)
                            if up>=2*k-2*((109-w)//3)+4*q:
                                reduced[q]+=1
                                possible.append((q,T))
                        if not possible:continue
                        if p==0 and (0,0) in pairs:continue
                        menu=[pair(x,y,k,p,h) for x,y in pairs]
                        if not all(menu):continue
                        mn,mx,gap=fold(tuple(sorted(menu)))
                        for q,T in possible:
                            if all(L<=v<=H and (not G or (v-L)%G==0)
                                   for v,L,H,G in zip(T,mn,mx,gap)):
                                hits[q]+=1
            for q in sorted(allowed):
                print(r,j,k,q,raw[q],reduced[q],hits[q],flush=True)
def main():
    root=Path(sys.argv[1]);cov=Path(sys.argv[2])
    scan(root,cov,tuple(map(int,sys.argv[3:])) if len(sys.argv)>3 else None)
if __name__=='__main__':main()
