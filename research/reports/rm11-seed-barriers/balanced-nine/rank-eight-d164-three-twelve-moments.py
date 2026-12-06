from math import comb
n=31;J=(10,11,12,13,14,15)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(j,a):return sum((-1)**i*C(a,i)*C(n-a,j-i) for i in range(j+1))
M=[[K(j,0)+K(j,n),*[2*K(j,a) for a in J]] for j in range(0,n+1,2)]
s=[(n-2*j)**2-1 for j in J];g=256*n-n*n-255
out=[]
for a in range(4):
    for b in range(4-a):
        for c in range(min(255-a-b,(g-s[0]*a-s[1]*b)//s[2])+1):
            for d in range(min(255-a-b-c,(g-s[0]*a-s[1]*b-s[2]*c)//s[3])+1):
                r=g-s[0]*a-s[1]*b-s[2]*c-s[3]*d
                if r<0 or r%s[4]:continue
                e=r//s[4];f=255-a-b-c-d-e
                if f>=0 and all((v:=m[0]+sum(x*y for x,y in zip(m[1:],(a,b,c,d,e,f))))>=0 and v%512==0 for m in M):
                    out.append((a,b,c,d,e,f))
assert len(out)==229 and min(a+b+c for a,b,c,*_ in out)==62
print("229 enumerators, each with at least 62 directions of size 10, 11, or 12")
