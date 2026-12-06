from math import comb
n=29;J=[10,11,12,13,14]
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(j,a):return sum((-1)**i*C(a,i)*C(n-a,j-i) for i in range(j+1))
M=[[K(j,0)+K(j,n),*[2*K(j,a) for a in J]] for j in range(0,n+1,2)]
s=[(n-2*j)**2-1 for j in J]; goal=256*n-n*n-255
out=[]
for a in range(11):
    for b in range(min(256-a,goal//s[1]+1)):
        for c in range(min(256-a-b,goal//s[2]+1)):
            rem=goal-s[0]*a-s[1]*b-s[2]*c
            if rem<0 or rem%s[3]:continue
            d=rem//s[3];e=255-a-b-c-d
            if e>=0 and all((z:=v[0]+sum(u*w for u,w in zip(v[1:],(a,b,c,d,e))))>=0 and z%512==0 for v in M):
                out.append((a,b,c,d,e))
assert len(out)==132 and min(v[0]+v[1] for v in out)==48
print("132 enumerators, all with at least 48 directions of size 10 or 11")
