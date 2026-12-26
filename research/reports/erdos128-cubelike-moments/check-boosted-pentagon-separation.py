from itertools import product
from fractions import Fraction as F

def partitions(n):
    if not n:yield ()
    else:
        for pre in partitions(n-1):
            for z in range(max(pre,default=-1)+2):yield pre+(z,)

def adjacent(i,j):return (i-j)%5 in (1,4)

def covered_counts(pattern,ids,j,k):
    allowed={i for i,x in enumerate(pattern) if adjacent(x,j)}
    counts=[0]*(k+1)
    pairs=[(i,(i+1)%5) for i in range(5)]
    for bits in range(1<<k):
        if any(x in allowed and y in allowed and (bits>>ids[x]&1) and (bits>>ids[y]&1) for x,y in pairs):
            counts[bits.bit_count()]+=1
    return counts

P=F(47,50)
hi=F(0); arg=None; cases=0
for IDS in partitions(5):
    k=max(IDS)+1
    wp=[P**a*(1-P)**(k-a) for a in range(k+1)]
    for A in product(range(5),repeat=k):
        # Global rotation can arrange first identity in type 0.
        if A[0]:continue
        seq=[A[i] for i in IDS]
        v=sum(sum(w*c for w,c in zip(wp,covered_counts(seq,IDS,j,k))) for j in range(5))/5
        cases+=1
        if v>hi:hi,arg=v,(IDS,A)
f=P*P*(3-2*P)
boosted=P*P+F(2,5)*P*(f-P)
print('cases',cases,'max',hi,float(hi),arg,'boosted',boosted,float(boosted))
assert hi==P*P and hi<F(449,500)<boosted
