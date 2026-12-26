from itertools import combinations, product
from collections import Counter
from rank5_energy import H
N=32
ALL=(1<<N)-1
def mask(pred): return sum(1<<y for y in range(N) if pred(y))
def rank(rows):
    e={}
    for n in rows:
        while n:
            p=n.bit_length()-1
            if p not in e:e[p]=n;break
            n^=e[p]
    return len(e)
def small(m):
    for a in range(3,min(m,6)):
        base=[0]+[1<<i for i in range(a)]
        for extra in combinations([x for x in range(1<<a) if x not in base],m-a-1):
            for signs in product((-1,1),repeat=len(extra)):
                c=[0]*32
                for x in base:c[x]=1
                for x,v in zip(extra,signs):c[x]=v
                spectrum=H(c)
                B=mask(lambda y:spectrum[y]%3!=0)
                yield a,base,extra,signs,B
pairs=list(combinations(range(5),2))
l=[mask(lambda y: (x&y).bit_count()%2) for x in range(32)]
q=[mask(lambda y: y>>i&1 and y>>j&1) for i,j in pairs]
Q=set()
for b in range(1<<10):
    m=[0]*5;w=0
    for p,(i,j) in enumerate(pairs):
        if b>>p&1:m[i]^=1<<j;m[j]^=1<<i;w^=q[p]
    if rank(m)!=2:continue
    for z in l:
        t=w^z
        if t.bit_count()==16:Q.add(t);Q.add(t^ALL)
assert len(Q)==8680
Z0=[8,0,4,2,0]; Z1=[0,4,2,3,1]
res=Counter()
for a,A,x,sgn,E in small(6):
    s=E.bit_count()
    if s not in (12,18):continue
    for B in Q:
        h=(B&E).bit_count()
        if 16+s-h>18:continue
        hist=[32-16-s+h,s-h,0,16-h,h]
        base=sum(Z1[k]*n for k,n in enumerate(hist))
        best=base+sum(sorted(Z0[k]-Z1[k] for k,n in enumerate(hist) for _ in range(n))[:6])
        res[s,h,best]+=1
print('balanced rank-two support masks',len(Q))
print('surviving triples: (six-support size, overlap, lower bound) -> case count')
print(sorted(res.items()))
for r in range(3,6):
    print('local6 affine rank',r,Counter(B.bit_count() for a,_,_,_,B in small(6) if a==r))
phase_cases=Counter()
planes=Counter()
for a,A,x,sgn,E in small(6):
    if E.bit_count()!=18: continue
    c=[0]*32
    for z in A:c[z]=1
    for z,v in zip(x,sgn):c[z]=v
    neg=mask(lambda y:H(c)[y]%3==2)
    for B in Q:
        if B&~E:continue
        for t in l+[r^ALL for r in l]:
            W=B&(t^neg)
            p=W.bit_count()
            phase_cases[p]+=1
            if p==4:
                pts=[i for i in range(32) if W>>i&1]
                planes[int(pts[0]^pts[1]^pts[2]^pts[3]==0)]+=1
print('phase section sizes',sorted(phase_cases.items()),'for four-point sections, plane flag:',dict(planes))
