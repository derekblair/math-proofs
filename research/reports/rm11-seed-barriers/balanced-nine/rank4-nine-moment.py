"""Independent direct-character scalar and signed-pin moment check."""
from itertools import combinations, product
from functools import lru_cache

N=16; BUDGET=12; SIZE=9; OUT=128-N
basis={0,1,2,4,8}
signs=(-1,1)
char=[[(-1)**((x&y).bit_count()%2) for x in range(N)] for y in range(N)]
def H(a):
    return [sum(x*y for x,y in zip(row,a)) for row in char]
@lru_cache(None)
def valves(a,k):
    return tuple((t*t,a*t,s*t) for t in range(-k,k+1,2) if (a+t-2)%4==0
                 for s in signs if s*(a-3*t) in (6,-2,-10,-18))
def scalar(A,k):
    choices=[valves(a,k) for a in tuple(A)+(0,)*OUT]
    if not all(choices): return False
    e=tuple((min(d[0] for d in D),max(d[0] for d in D)) for D in choices)
    c=tuple((min(d[1] for d in D),max(d[1] for d in D)) for D in choices)
    return (sum(x[0] for x in e)<=128*k<=sum(x[1] for x in e)
            and sum(x[0] for x in c)<=128*k
            and sum(x[1] for x in c)>=128*max(0,2*k-BUDGET))
def moment(A,k):
    R={(0,0,0)}
    for a in A:
        R={(i+u,j+v,l+w) for i,j,l in R for u,v,w in valves(a,k) if i+u<=128*k}
    out=set()
    for e,c,b in R:
        q,cr=divmod(128*k-c,128)
        z,er=divmod(128*k-e-4*OUT,32)
        if cr or er or not 0<=q<=min(k,BUDGET-k) or not 0<=z<=OUT:continue
        mass=b-2*OUT+8*z
        if abs(mass)<=16*k:out.add((q,mass))
    return out
hist={}; checked=0
for xs in combinations(sorted(set(range(N))-basis), SIZE-len(basis)):
    for sign in product(signs,repeat=len(xs)):
        raw=[int(x in basis) for x in range(N)]
        for x,s in zip(xs,sign):raw[x]=s
        F=[(x+1)%3-1 for x in H(raw)]
        A=tuple(sorted(8*x for x in H(F)))
        u=8*sum(bool(x) for x in F)
        hist[A,u]=hist.get((A,u),0)+1
        checked+=1
hits=[]
for (A,u),count in hist.items():
    for k in range(u%2,13,2):
        if not scalar(A,k):continue
        hits.append((A,u,k,count,moment(A,k)))
assert checked==5280 and len(hits)==4 and sum(h[3] for h in hits)==190
assert all(u==48 and k==12 and R=={(0,-96)} for _,u,k,count,R in hits)
for A,u,k,count,R in sorted(hits):print(A,"weight",u,"corrections",k,"charts",count,"relaxed",sorted(R))
print("normalized rows",checked,"distinct signed histograms",len(hist),"scalar-compatible rows",190,"signed-pin compatible",0)
