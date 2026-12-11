from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def K(r,w):return sum((-1)**i*C(w,i)*C(21-w,r-i) for i in range(r+1))
J=(8,9,10)
M=[[K(r,0)+K(r,21),*[2*K(r,j) for j in J]] for r in range(0,22,2)]
seen=good=0
for exc in range(8):
    rest=255-int(bool(exc))
    for a in range(rest+1):
        for b in range(rest-a+1):
            v=(a,b,rest-a-b)
            if sum(x*(21-2*j)**2 for x,j in zip(v,J))+bool(exc)*(21-2*exc)**2!=256*21-21**2:
                continue
            seen+=1
            vals=[q[0]+sum(x*y for x,y in zip(v,q[1:]))+2*bool(exc)*K(r,exc) for r,q in zip(range(0,22,2),M)]
            if all(z>=0 and z%512==0 for z in vals):good+=1
assert (seen,good)==(268,0)
print("All 268 candidate 21-point affine weight enumerators fail.")
