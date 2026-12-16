from itertools import combinations
from functools import cache
from collections import Counter
from math import factorial
from time import monotonic
V=[(1,a,b) for a in range(3) for b in range(3)]+[(0,1,b) for b in range(3)]+[(0,0,1)]
L=[{i for i,p in enumerate(V) if sum(x*y for x,y in zip(p,a))%3==0} for a in V]
X=(1<<13)-1
not_on=[sum(1<<j for j,ll in enumerate(L) if p not in ll) for p in range(13)]
off=[tuple(sorted(set(range(13))-ll)) for ll in L]
pair=[[[not_on[p]&not_on[q] for q in colors] for p in colors] for colors in off]
def ibnd(r):
    if r<1:return 1
    n=factorial(r)**9
    low,hi=1,factorial(r)+1
    while hi**r<=n:hi*=2
    while hi-low>1:
        m=(hi+low)//2
        if m**r<=n:low=m
        else:hi=m
    return low
D=[ibnd(r) for r in range(10)]
D[2]=16 # a simple 2-regular bipartite graph on nine rows: at most four cycles
@cache
def budget(mask,l):
    ps=pair[l];d=[[((mask&ps[p][q]).bit_count() if p!=q else 0) for q in range(9)] for p in range(9)]
    todo=set(range(9)); C=[]
    while todo:
        comp={min(todo)}
        while True:
            nextx={q for q in todo-comp if any(d[p][q]==1 for p in comp)}
            if not nextx:break
            comp|=nextx
        C.append(tuple(sorted(comp)));todo-=comp
    k=len(C); J=1<<k; A=J-1
    cross=[[min(d[p][q] for p in C[i] for q in C[j]) if i!=j else 0 for j in range(k)] for i in range(k)]
    sizes=[0]*J; memo=[10**80]*J
    for s in range(1,J):
        b=s&-s; j=b.bit_length()-1
        sizes[s]=sizes[s-b]+len(C[j])
        if s==b:memo[s]=1
    best=10**80
    for s in range(1,J):
        unknown=9-sizes[s]
        if unknown<=3:
            best=min(best,memo[s]);continue
        if memo[s]>=best:continue
        a=tuple(i for i in range(k) if (s>>i)&1)
        rest=tuple((j,min(cross[i][j] for i in a)) for j in range(k) if not (s>>j)&1)
        anchor=[p for i in a for p in C[i]]
        future=[q for j,_ in rest for q in C[j]]
        high=sum(min(d[p][q] for p in anchor)>2 for q in future)
        if unknown+high<=7:best=min(best,memo[s]*16)
        for j,r in rest:memo[s|(1<<j)]=min(memo[s|(1<<j)],memo[s]*D[r])
    return best
def bits(n):
    while n:
        b=n&-n;yield b.bit_length()-1;n-=b
single={}; terminal={}
for k in range(4,8):
    a=Counter(); b=Counter()
    for S in combinations(range(13),k):
        m=sum(1<<j for j in S)
        a0=min(budget(m,j) for j in S)
        b0=min(budget(m,j)*terminal.get(m^(1<<j),1) for j in S)
        a[a0]+=1;b[b0]+=1;single[m]=a0;terminal[m]=b0
    print(k, "single", sorted(a.items()), "terminal", sorted(b.items()),flush=True)
print("Bregman:",D)
