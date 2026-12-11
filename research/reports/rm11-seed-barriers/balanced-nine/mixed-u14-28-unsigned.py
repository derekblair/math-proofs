from collections import defaultdict,Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path
a=run_path('high-support-bounds.py')
Q,ALL,H,mask=[a[x] for x in ('Q','ALL','H','mask')]
def one(S):
    return H([int(i in S) for i in range(32)])
def chi(x,y):return (x&y).bit_count()&1
def flip(B,r):return mask(lambda y: B>>(y^r)&1)
def span(v):
    X={0}
    for x in v:X|={p^x for p in X}
    return X
def comp(R):return [v for v in range(32) if all(not chi(v,w) for w in R)]
hi=[4^x for x in [0,1,2,3,4]]
Ahi=one(hi)
F=mask(lambda y:Ahi[y]%3!=0)
lowData=[]
for B in Q:
    if B&~F: continue
    rad=[r for r in range(32) if (B^flip(B,r)) in (0,ALL)]
    D=comp(rad)
    vec=next(x for x in range(32) if all(chi(x,v)==((B>>v^B)&1) for v in rad))
    assert len(D)==4 and vec not in D
    lo=[0]+[x^vec for x in D]; Alo=one(lo)
    lowData.append((B,lo,Alo))
print("contained low masks",len(lowData),flush=True)
catalog=defaultdict(lambda:defaultdict(set))
for line in Path('even-six-census.tsv').read_text().splitlines():
    E,S,P=map(int,line.split())
    catalog[E][S].add(P)

stats=Counter(); live=set(); unsignedLow=defaultdict(list)
for B,lo,Alo in lowData:
    for i,j in combinations([y for y in range(32) if not B>>y&1],2):
        E=B|(1<<i)|(1<<j)
        rr=[r for r in range(1,32) if flip(E,r)==E]
        if not rr:continue
        if len(rr)!=1:continue
        r,=rr
        step=1<<(r.bit_length()-1)
        lift=[y for y in range(32) if not y&step]
        root=[y^r if y&step else y for y in range(32)]
        lut={y:i for i,y in enumerate(lift)}
        fold=[lut[y] for y in root]
        bE=sum(1<<k for k,y in enumerate(lift) if E>>y&1)
        for bS,patterns in catalog[bE].items():
            V=[x^step if chi(x,r) else x for x in lift]
            for half in (0,step):
                S=[V[x]^half for x in range(16) if bS>>x&1]
                Du=one(S)
                Z=[11-max(abs(2*Alo[y]+Ahi[y]+Du[y]),abs(Ahi[y]-Du[y]),abs(2*Alo[y]-Ahi[y]-Du[y])) for y in range(32)]
                stats['unsigned candidates']+=1
                direct=any(abs(sum((-1)**chi(z,q)*sum((-1)**chi(y,v) for v in pts)
                                         for z,pts in enumerate((lo,lo,hi,S))))>11
                           for y in range(1,32) for q in range(4))
                assert direct == (min(Z[1:])<0)
                if direct:continue
                stats['passing unsigned alone']+=1
                unsignedLow[tuple(lo)].append((r,tuple(S),tuple(Z)))
                # Affine character modulation may fix the first sign, but
                # both relative signs of the product of the four cells are allowed.
                fir=F^E
                need=12-fir.bit_count()
                for P in patterns:
                    neg=mask(lambda y: ((P>>fold[y])&1)^chi(y,half)^int(Ahi[y]%3==2))&B
                    for t in (neg,neg^B):
                        if t.bit_count()!=need:continue
                        U0=t|fir
                        assert U0.bit_count()==12
                        stats['signed phase and unsigned']+=1
                        live.add((U0,tuple(Z[1:]),r,tuple(lo),tuple(S)))
print(dict(stats),'joint choices',len(live))
print('normalized low spatial supports',len(unsignedLow),'short zero masks',len({s[0] for s in live}))
Path('mixed-u14-28-live.txt').write_text('\n'.join(repr(x) for x in sorted(live))+'\n')

\nassert stats["unsigned candidates"]==408576 and not stats["passing unsigned alone"] and not live\n