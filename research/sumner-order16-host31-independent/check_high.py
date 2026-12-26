from fractions import Fraction
from math import comb

rows = []
for n in range(30, 33):
    for q in (2*n-3, 2*n-4):
        for m in range(n-2,31):
            deficit=q*m-q*(q-1)//2
            assert deficit>=0 and q-1-m>=25
            safe=m-deficit//(m-14)
            k=min(j for j in range(1,5) if 2*(16-j)-2<=safe)
            assert k<=4 and 15-(15-k)>=k
            rows.append((n,q,m,safe,k))
assert len(rows)==12
print("n,Q,m,safe,k:")
for row in rows:
    print(*row)

# Signed rooted trees, with two signs for each child type.
R=[0,1]
for n in range(2,17):
    f=[1]+[0]*(n-1)
    for j in range(1,n):
        f=[sum(f[k-j*t]*comb(2*R[j]+t-1,t)
               for t in range(k//j+1)) for k in range(n)]
    R.append(f[-1])
assert R[16]==3466799104
print("R16 =",R[16])
