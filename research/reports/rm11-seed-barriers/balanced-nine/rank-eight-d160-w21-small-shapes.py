from itertools import combinations,product
from collections import Counter

PAL=(6,-2,-10,-18)
def H(a):return [sum(t*(-1)**((y&x).bit_count()%2) for x,t in enumerate(a)) for y in range(len(a))]
def shape_bank(smax):
    for r in range(smax):
        for s in range(r+1,min(smax,1<<r)+1):
            S=(0,*(1<<j for j in range(r)))
            for E in combinations([x for x in range(1<<r) if x not in S],s-len(S)):
                for Sg in product((1,-1),repeat=len(E)):
                    v=[0]*(1<<r)
                    for x in S:v[x]=1
                    for x,f in zip(E,Sg):v[x]=f
                    a=[(((-1)**r*t+1)%3)-1 for t in H(v)]
                    A=[(128>>r)*x for x in H(a)] + [0]*(128-(1<<r))
                    yield r,s,(128>>r)*sum(t!=0 for t in a),Counter(map(abs,A))

def hist_feasible(k,A,bmin):
    J=list(range(2,k+1,4))
    contribution={j:((j*j-4)//32, (0 if j<=6 else 1 if j<=14 else 3)) for j in J}
    allowed={
        t:[contribution[j] for j in J
           if t in {abs(3*(-1 if j%8==2 else 1)*j + p) for p in PAL}]
        for t in A
    }
    if not all(allowed.values()):return False
    s1=4*k-16; cap=(2*k-24-bmin)//2
    V={(0,0)}
    for t in sorted(A,reverse=True):
        for _ in range(A[t]):
            V={(u+x,v+y) for u,v in V for x,y in allowed[t] if u+x<=s1 and v+y<=cap}
            if not V:return False
    return any(u==s1 for u,v in V)

w=21;m=19;smax=6
for k in range(12,21,2):
    V={(5,6,84,7)}
    for r,s,u,A in shape_bank(smax):
        if r==5 or s<=5 and k<=16:continue
        if hist_feasible(k,A,4):V.add((r,s,u,7))
    print("w",w,"k",k,sorted(V))
    for r,s,u,rank in sorted(V):
        pmin=(2 if r==2 and u==32 else 1 if (r,u) in [(1,64),(3,48)] else 0)
        if r==5 and k==12:pmin=4 # local marked paired rank-five replay
        print(" targets",r,s,u,rank,[(p,w-p-k,128+w-3*p-u,m-s) for p in range(pmin,min(w-k,w//2)+1)])
