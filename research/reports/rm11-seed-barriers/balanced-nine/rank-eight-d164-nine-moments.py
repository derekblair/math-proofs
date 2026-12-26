from math import comb
def C(n,k):return comb(n,k) if 0<=k<=n else 0
n=25
J=(9,10,11,12)
def K(j,a):return sum((-1)**i*C(a,i)*C(n-a,j-i) for i in range(j+1))
M=[[K(j,0)+K(j,n),*[2*K(j,a) for a in J]] for j in range(0,n+1,2)]
score=[(n-2*j)**2-1 for j in J]
goal=256*n-n*n-255
rows=[]
for a in range(256):
    for b in range(256-a):
        rem=goal-score[0]*a-score[1]*b
        if rem<0 or rem%score[2]:continue
        c=rem//score[2]
        d=255-a-b-c
        if d<0:continue
        v=(a,b,c,d)
        if all((u:=z[0]+sum(x*y for x,y in zip(v,z[1:])))>=0 and u%512==0 for z in M):
            rows.append(v)
assert len(rows)==11 and min(v[0] for v in rows)==31
print("11 enumerators; each contains at least 31 directions of smaller weight nine")
