from collections import Counter
from itertools import combinations, product
PAL = (12, -4, -20, -36)

def H(v):
    v=list(v)
    d=1
    while d<len(v):
        for k in range(0,len(v),2*d):
            for j in range(k,k+d):
                a,b=v[j],v[j+d]
                v[j],v[j+d]=a+b,a-b
        d*=2
    return v

T=tuple((10-2*n, (-1)**(1+(n//2)%2)) for n in range(0,11,2))
for r in range(3,7):
    lift=128//(1<<r)
    allowed={}
    for phase in (0,1,2):
        vals={s*(-1)**b*v+6*t for t,s in T for v in PAL
              for b in ((0,1) if phase==2 else (phase,))}
        allowed[phase]={h//(2*lift) for h in vals if h%(2*lift)==0}
    fixed=(0,)+tuple(1<<j for j in range(r))
    cnt={i:Counter() for i in range(3)}
    sign_geoms={i:Counter() for i in range(3)}
    for extras in combinations((x for x in range(1<<r) if x.bit_count()>=2),8-len(fixed)):
        for signs in product((1,-1),repeat=len(extras)):
            v=[0]*(1<<r)
            for x in fixed:v[x]=1
            for x,s in zip(extras,signs):v[x]=s
            # Inverse 1/2^r exists in F3. Its global sign is
            # immaterial, but use the exact inverse for the integer row.
            a=[(((-1)**r*x+1)%3)-1 for x in H(v)]
            B=H(a)
            w=lift*sum(x!=0 for x in a)
            for phase in cnt:
                if set(B)<=allowed[phase]:
                    cnt[phase][w]+=1
                    sign_geoms[phase][(w,tuple(sorted(abs(x) for x in B if x)))] += 1
    print(r, 'allowed',allowed)
    for phase in cnt: print(phase, cnt[phase], len(sign_geoms[phase]))

v=[0]*64
for x in (0,1,2,4,8,16,32,63):v[x]=1
a=[(x+1)%3-1 for x in H(v)]
B=H(a)
assert all(x==(13 if y in (0,1,2,4,8,16,32,63) else -3) for y,x in enumerate(B))
assert 2*sum(x!=0 for x in a)==58
assert [t for t in (8,4,0,-4,-8) if abs(52-6*t) in tuple(map(abs,PAL))]==[8]
