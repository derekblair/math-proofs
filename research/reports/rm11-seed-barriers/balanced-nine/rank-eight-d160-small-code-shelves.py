from math import comb
from collections import Counter

def C(n,k):return comb(n,k) if 0<=k<=n else 0
def solve(n,J):
    def K(j,a):return sum((-1)**i*C(a,i)*C(n-a,j-i) for i in range(j+1))
    M=[[K(j,0)+K(j,n),*[2*K(j,a) for a in J]] for j in range(0,n+1,2)]
    s=[(n-2*j)**2-1 for j in J]
    out=[]
    def rec(i,a,left,rem):
        if rem<0:return
        if i==len(J)-2:
            if rem%s[i]:return
            c=rem//s[i];d=left-c
            if d>=0 and all((t:=v[0]+sum(x*y for x,y in zip(v[1:],a+[c,d])))>=0 and t%512==0 for v in M):
                out.append(a+[c,d])
            return
        for j in range(1+min(left,rem//s[i])):
            rec(i+1,a+[j],left-j,rem-j*s[i])
    rec(0,[],255,256*n-n*n-255)
    return out
for n in (15,17,19):
    J=[2,*range(4,(n+1)//2)]
    V=solve(n,J)
    print(n,J,len(V),flush=True)
    for j in range(2,7):
        if j in J:
            ix=J.index(j)
            print(j,'min',min(v[ix] for v in V),'max',max(v[ix] for v in V),flush=True)
    for a,b in ((4,5),(4,6),(5,6)):
        if b not in J:continue
        print((a,b),min(v[J.index(a)]+v[J.index(b)] for v in V),flush=True)
