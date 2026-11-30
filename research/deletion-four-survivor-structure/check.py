#!/usr/bin/env python3
"""Exact fourth-survivor controls: literal rows versus fixed-duty oracle."""
from itertools import combinations, product
from math import comb, gcd
from random import Random

def literal(bits):
    o=[0]*16
    for a,b,c,d in combinations(bits,4):
        o[8*a+4*b+2*c+d]+=1
    return o

def preceding(bits):
    x=0; z=[]
    for b in bits:
        if b: z.append(x)
        else: x+=1
    return z,x

def alt_duty(j,l):
    if not j or not l: return 0
    g=gcd(j,l)
    numerator=j*j*l*l-j*j-l*l+g*g
    assert numerator%12==0
    return numerator//12

def alt_word(n):
    return ((n*n-1)*(n*n-9) if n%2 else n*n*(n*n-4))//192 if n>=3 else 0

def label(bits):
    i=0
    for b in bits: i=2*i+b
    return i

def hull_score(j,l,w):
    """Exact maximum of a linear row contrast, using O(j^2 l^2) states."""
    const=2*(w[0]*comb(l,4)+w[15]*comb(j,4))
    if not j or not l:
        return const//2
    G=[sum(w[label([1]*r+[0]+[1]*(3-r))]*comb(t,r)*comb(j-t,3-r)
           for r in range(4)) for t in range(j+1)]
    a,b,c,d,e,f=[w[k] for k in [3,5,6,9,10,12]]
    cross=b-c-d+e
    const+=2*(G[j]*l+f*comb(j,2)*comb(l,2))
    one=[2*sum(w[label([0]*r+[1]+[0]*(3-r))]*comb(z,r)*comb(l-z,3-r)
               for r in range(4)) for z in range(l+1)]
    prev={0:[0]+[None]*l}
    for i in range(1,j+1):
        coeff2=(j-i)*(a-2*b+d)+(i-1)*(d-2*e+f)-cross
        coeff1=(j-i)*(-a+2*l*c+d-2*l*e)+(i-1)*(-d+2*l*e+(1-2*l)*f)+2*(G[i-1]-G[i])
        fi=[one[z]+coeff2*z*z+coeff1*z for z in range(l+1)]
        nex={}
        for total,values in prev.items():
            best=None
            for z,v in enumerate(values):
                if v is not None and (best is None or v>best): best=v
                if best is not None:
                    target=total+z
                    if target not in nex: nex[target]=[None]*(l+1)
                    nex[target][z]=best+fi[z]
        prev=nex
    out=max(cross*total*total+max(v for v in values if v is not None)
            for total,values in prev.items())+const
    assert out%2==0
    return out//2

def witness_digits(j,l):
    """Word with z_i=floor(l*i/j) (i indexed 1..j)."""
    if not j: return [0]*l
    z=0; bits=[]
    for i in range(1,j+1):
        k=l*i//j;bits.extend([0]*(k-z));bits.append(1);z=k
    bits.extend([0]*(l-z))
    return bits

def run():
    rng=Random(1049)
    contrasts=[tuple(int(i==k) for i in range(16)) for k in range(16)]
    contrasts += [tuple(-x for x in w) for w in contrasts]
    contrasts += [tuple(rng.randrange(-9,10) for _ in range(16)) for _ in range(16)]
    ctr=0; optics=0
    for n in range(4,12):
        best={(j,k):None for j in range(n+1) for k in range(len(contrasts))}
        maxalt=[0]*(n+1)
        for bits in product((0,1),repeat=n):
            r=literal(bits); j=sum(bits);z,l=preceding(bits)
            D=sum((y-x)*(l-y+x) for x,y in combinations(z,2))
            assert D==r[5]+r[10] and D<=alt_duty(j,l)
            maxalt[j]=max(maxalt[j],D);ctr+=1
            for k,w in enumerate(contrasts):
                v=sum(a*b for a,b in zip(r,w)); old=best[j,k]
                if old is None or old<v: best[j,k]=v
        for j,l in ((i,n-i) for i in range(n+1)):
            assert maxalt[j]==alt_duty(j,l)
            r=literal(witness_digits(j,l)); assert r[5]+r[10]==maxalt[j]
            for k,w in enumerate(contrasts):
                assert hull_score(j,l,w)==best[j,k],(n,j,k,w)
                optics+=1
        assert max(maxalt)==alt_word(n)
        r=literal([i%2 for i in range(n)]);assert r[5]+r[10]==max(maxalt)
    assert ctr==4080 and optics==3264,(ctr,optics)
    print("literal rows",ctr,"exact duty/linear-support checks",optics)

if __name__=="__main__": run()
