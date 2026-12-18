from collections import defaultdict
from math import comb
def cap(b):
    return 31 if b==16 else 2*b-2
def parts(rem,least=1):
    if rem==0:
        yield ()
    for x in range(least,rem+1):
        for tail in parts(rem-x,x):
            yield (x+1,)+tail
c=0
for e in range(1,17):
    for S in parts(e):
        if max(S)==17:
            assert e==16 and S==(17,)
            continue
        c+=1
        used=0
        for b in sorted(S,key=lambda b:cap(b)-b,reverse=True):
            assert used+cap(b)<=17+e
            used+=b
assert c==913
# OGF product for each attached-leaf inventory with the child count
# collapsed to 0/1/2+. None of the count's weights come from JS.
sizes={1:{1:1}}
full=None
for root_n in range(2,18):
    M=root_n-1
    dp={(0,0,0):1}
    for sz,types in sizes.items():
        for leaves,k in types.items():
            D=defaultdict(int)
            for (used,lc,q),w in dp.items():
                for i in range((M-used)//sz+1):
                    D[used+i*sz,lc+i*leaves,min(2,q+i)]+=w*comb(2*k+i-1,i)
            dp=D
    attached=defaultdict(int)
    full=defaultdict(int)
    for (n,leaves,q),weight in dp.items():
        if n==M:
            attached[leaves]+=weight
            full[leaves+(q==1)]+=weight
    sizes[root_n]=attached
assert sum(full.values())==17873508798
lo=sum(w for k,w in full.items() if k<=6 or k>=15)
remaining=sum(w for k,w in full.items() if 7<=k<=14)
assert lo==4581526441 and remaining==13291982357
print('PASS exact 913 smaller incoming partitions; size17 few/high leaves',lo,'remaining',remaining)
print(sorted(full.items()))
R={n:sum(types.values()) for n,types in sizes.items()}
def multiset(T,m):
    D=[1]+[0]*m
    for b,k in T.items():
        P=[0]*(m+1)
        for j,v in enumerate(D):
            for i in range((m-j)//b+1):
                P[j+i*b]+=v*comb(k+i-1,i)
        D=P
    return D
def strict(k):
    m=k-2
    L=multiset({b-1:R[b] for b in range(2,m+2)},m)
    D=multiset({b:R[b] for b in range(1,m+1)},m)
    return sum(L[i]*D[m-i] for i in range(m+1))
prev=sum(strict(k) for k in range(2,18))
new=strict(18)
assert (prev,new,prev+new)==(29261249800,125848620453,155109870253)
print('PASS exact stable totals: prior',prev,'new strict',new,'total',prev+new)
