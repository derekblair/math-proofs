from math import comb, prod
# Partition numbers for finite O-lattice modules in the small range.
P=[1]+[0]*12
for r in range(1,13):
    for n in range(r,13):
        P[n]+=P[n-r]
def gl(t,q):
    return prod(q**t-q**i for i in range(t))
def pairs(k):
    assert k%2==0
    return sum(P[u//2]*P[(k-u)//2]*2**((k-u)*(comb(u//2,2)+u))
               for u in range(0,k+1,2))
def inversions(k):
    return max((gl(t,4)//gl(t,2))*2**(t*(k-2*t)) for t in range(k//2+1))
small=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289]
def lower(m):
    if m<=10:return small[m]
    z=(-3,-2,-1)[m%3]; r,d=(2*m+z)//3,(m-z)//3
    return 2**((r*r*d+r*d)//2-d*d-r*r)
for a in range(13):
    k=a-a%2
    U=pairs(k)*(inversions(k) if a%2 else 1)
    L=lower(a+2)
    assert U<L,(a,k,U,L)
    print(a,k,U.bit_length(),L.bit_length())
for x in [0,1,2,3]:
    a=x+13
    assert 6*a**3-54*a*a-258*a-452 == 6*x**3+180*x*x+1380*x+250
print("ODD-COMPLEMENT-FIXEDFREE-EVEN-SLICE-PASS")
