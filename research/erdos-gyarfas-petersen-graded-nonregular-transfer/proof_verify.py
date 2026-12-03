from itertools import combinations
from collections import Counter
from math import gcd,isqrt
from pathlib import Path
import json

root=Path(__file__).resolve().parent
arms=((0,2,1),(0,3,4,1),(0,5,6,1))
E={}
for w,x in zip(arms,(0,1,2)):
    for j,(a,b) in enumerate(zip(w,w[1:])):
        E[a,b]=x if j==0 else 0
        E[b,a]=-E[a,b]

def mul(x,y):
    n=len(x)
    return (0,)+tuple(sum(x[j>>i]*y[(1<<i)+(j&((1<<i)-1))]for i in range(j.bit_length())) for j in range(1,n))

def inv(x):
    # Invert in the degree filtration using the unit constant coefficient.
    b=[0,1]+[0]*(len(x)-2)
    for j in range(2,len(x)):
        b[j]=-sum(x[j>>i]*b[(1<<i)+(j&((1<<i)-1))]for i in range(j.bit_length()-1))
    return tuple(b)

def step(x,g):
    if not g:return x
    b=list(x)
    for j in range(2,len(x)):
        i=j;s=1
        while i>1 and (i&1)==abs(g)-1:
            i>>=1
            s=1 if g>0 else -s
            b[j]+=s*x[i]
            if g>0:break
    return tuple(b)

def grade(x):
    return next(i.bit_length()-1 for i in range(2,len(x))if x[i])

def weight(d,w):
    assert len(w)>1 and w[0]==w[-1] and len(set(E))==16
    I=(0,1)+(0,)*((1<<(d+1))-2)
    g=I;V=[]
    for a,b in zip(w,w[1:]):
        V.append((a,g))
        g=step(g,E[a,b])
    assert g==I and len(set(V))==len(V)
    inverses={g:inv(g)for v,g in V}
    D=set()
    for (a,x),(b,y) in combinations(V,2):
        if a!=b:continue
        h=mul(y,inverses[x]);j=mul(x,inverses[y])
        assert h!=I and mul(h,j)==I
        D.add(min(h,j))
    counts=Counter(map(grade,D))
    pairs=Counter(h[2:4] for h in D if grade(h)==1)
    tails=sum((d-k)*n for k,n in counts.items()if k>=2)
    return pairs,tails,counts

def locate(repo,local):
    a=root.parent/repo
    b=root.parent.parent/'petersen-class-ten-replay'/local
    return a if a.is_dir() else b

def packet(*names):
    R=[]
    for repo,local in names:
        p=locate(repo,local)
        assert p.is_dir(),p
        R+=json.loads((p/'charts.json').read_text())
        if (p/'exceptions.json').exists():
            R+=json.loads((p/'exceptions.json').read_text())['charts']
    return R

if __name__=='__main__':
    maps={
        3:[json.loads(((root.parent/'erdos-gyarfas-petersen-nilpotent-class-eight'/'chart.json') if (root.parent/'erdos-gyarfas-petersen-nilpotent-class-eight').is_dir() else root/'cubic.json').read_text())],
        4:packet(('erdos-gyarfas-petersen-class-ten-wide-prime','petersen-class10-wide-publish'),('erdos-gyarfas-petersen-class-ten-prime-seven','seven'),('erdos-gyarfas-petersen-class-ten-all-primes','five')),
        5:packet(('erdos-gyarfas-petersen-class-twelve-wide-prime','nilpotent12-wide')),
    }
    def chartbound(d,rec,p=None):
        normals=Counter();z=0
        for (x,y),n in rec[0].items():
            if p:
                x,y=x%p,y%p
                if not(x or y):
                    z+=n
                    continue
                u=pow(x or y,-1,p)
                v=(x*u%p,y*u%p)
            else:
                g=gcd(x,y)*(1 if (x,y)>(0,0) else -1)
                v=(x//g,y//g)
            normals[v]+=n
        return (d-1)*(max(normals.values(),default=0)+z)+rec[1]
    expected={3:(1,64,2,26),4:(7,256,4,539),5:(13,512,6,2853)}
    for d,RR in maps.items():
        records=[weight(d,r['w'])for r in RR]
        B=max(max(abs(x) for x in v)for r in records for v in r[0])
        G=max(chartbound(d,r)for r in records)
        L=max(len(r['w'])-1 for r in RR)
        assert (len(RR),L,B,G)==expected[d]
        assert 2*B*B<G
        print(d,len(RR),L,B,G)
