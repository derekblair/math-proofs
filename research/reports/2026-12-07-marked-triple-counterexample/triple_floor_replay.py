from itertools import permutations
from collections import Counter
from math import comb
V="abcxyzw"
R={tuple(e) for e in ("cx","xy","by","zb","zw","wa")}
while True:
    S=R|{(a,d) for a,b in R for c,d in R if b==c}
    if S==R: break
    R=S
deg={v:sum(v!=w and (v,w) not in R and (w,v) not in R for w in V) for v in V}
assert list(deg.values())==[4,4,4,4,2,2,4]
counts=Counter()
target=[]
for p in permutations(V):
    ix={v:i for i,v in enumerate(p)}
    if all(ix[u]<ix[v] for u,v in R):
        s="".join(v for v in p if v in "abc")
        counts[s]+=1
        if s=="abc": target.append("".join(p))
assert counts=={"abc":1,"acb":2,"bac":2,"bca":12,"cab":12,"cba":42}
assert target==["zwabcxy"] and sum(counts.values())==71>comb(8,4)
print("literal",counts,deg,target)
# Family: direct cut count; independently use lattice-path DP with a flag for b.
def family_dp(k):
    n=2*k+1
    f={(0,0,0):1}
    for t in range(2*n+2):
        for i in range(n+1):
            for j in range(n+1):
                b=t-i-j
                if b not in (0,1):continue
                z=f.get((i,j,b),0)
                if not z:continue
                if i<n:f[(i+1,j,b)]=f.get((i+1,j,b),0)+z
                if j<n and (b or j<k+1):f[(i,j+1,b)]=f.get((i,j+1,b),0)+z
                if not b and i>=k and j<=k+1:f[(i,j,1)]=f.get((i,j,1),0)+z
    return f.get((n,n,1),0)
for k in range(1,30):
    n=2*k+1; D=n+1
    N=sum(comb(i+j,i)*comb(2*n-i-j,n-i) for i in range(k,n+1) for j in range(k+2))
    assert family_dp(k)==N and N>comb(2*D,D)
    print(D,N,comb(2*D,D))
