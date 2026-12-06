from itertools import combinations,product
from collections import Counter

def parity(x):return x.bit_count()&1
def ev(x):return x|(parity(x)<<7)
def H(v):
    for h in (1,2,4,8,16,32):
        if h>=len(v):break
        for i in range(len(v)):
            if not i&h:v[i],v[i^h]=v[i]+v[i^h],v[i]-v[i^h]
    return v
def span(B):
    S=[0]
    for b in B:S += [x^b for x in S]
    return S
def subs(mask):
    s=mask
    while True:
        yield s
        if not s:break
        s=(s-1)&mask
def spaces(d):
    for piv in combinations(range(7),d):
        forbidden=sum(1<<p for p in piv)
        for rr in product(*(subs(((1<<p)-1)&~forbidden) for p in piv)):
            yield tuple(r|(1<<p) for p,r in zip(piv,rr))
C=Counter(); out=[]
for d in (4,5,6):
    n=1<<d
    for B in spaces(d):
        b=list(map(ev,B)); S=span(b)
        R=[sum((parity(a&z)<<j) for j,z in enumerate(b))for a in b]
        image=set(span(R)); rank=len(image).bit_length()-1
        if rank not in (4,6):continue
        valid=[c for c in range(n) if rank+2*(c not in image)==6]
        C[d,'spaces']+=1
        pivmask=sum(1<<(x.bit_length()-1) for x in B)
        for x in subs(127^pivmask):
            e=ev(x)^128
            W=[H([1-2*((((e^z).bit_count()//2)^((e^z)>>i))&1) for z in S])for i in range(8)]
            w=[x[0] for x in W]
            if d<6 and rank==4:
                C[d,'kernel']+=1
                if min(w)>=0:
                    C[d,'kernel allowed']+=1
                    if len(out)<30:out.append((B,e,'kernel',w))
            for c in valid:
                C[d,'factoring']+=1
                u=[x[c] for x in W]
                forced_one=free=0
                for i,(a,b) in enumerate(zip(w,u)):
                    plus=a+b>=0
                    minus=a-b>=0
                    if not (plus or minus):break
                    if not plus:forced_one|=1<<i
                    elif minus:free|=1<<i
                else:
                    if free or parity(forced_one):
                        C[d,'factoring allowed']+=1
                        if len(out)<30:out.append((B,e,c,w,u,forced_one,free))
print(dict(C),flush=True)
for x in out:print('survives',x)
assert sum(v for k,v in C.items() if k[1] in ("kernel","factoring"))==217184
assert not out
