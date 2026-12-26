from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def K(r,w):return sum((-1)**i*C(w,i)*C(25-w,r-i) for i in range(r+1))
n=0
for exception in range(10):
    rest=255-int(exception!=0)
    for a in range(rest+1):
        for b in range(rest-a+1):
            v=(a,b,rest-a-b)
            if sum(x*(25-2*j)**2 for x,j in zip(v,(10,11,12)))+bool(exception)*(25-2*exception)**2!=256*25-25**2:
                continue
            n+=1
            moments=[K(r,0)+K(r,25)+2*bool(exception)*K(r,exception)
                     +2*sum(x*K(r,j) for x,j in zip(v,(10,11,12))) for r in range(0,26,2)]
            assert any(x<0 or x%512 for x in moments)
assert n>0
print(f"All {n} possible weight enumerators fail.")
