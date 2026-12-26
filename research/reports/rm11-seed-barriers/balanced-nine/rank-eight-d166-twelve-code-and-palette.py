from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def K(r,w):return sum((-1)**i*C(w,i)*C(19-w,r-i) for i in range(r+1))
J=(7,8,9)
M=[[K(r,0)+K(r,19),*[2*K(r,j) for j in J]] for r in range(0,20,2)]
seen=good=0
for exc in range(7):
    rest=255-int(bool(exc))
    for a in range(rest+1):
        for b in range(rest-a+1):
            v=(a,b,rest-a-b)
            if sum(x*(19-2*j)**2 for x,j in zip(v,J))+bool(exc)*(19-2*exc)**2!=256*19-19**2:
                continue
            seen+=1
            vals=[q[0]+sum(x*y for x,y in zip(v,q[1:]))+2*bool(exc)*K(r,exc) for r,q in zip(range(0,20,2),M)]
            if all(z>=0 and z%512==0 for z in vals):good+=1
assert (seen,good)==(293,0)
print("All 293 candidate 19-point affine weight enumerators fail.")

def chi(x,y):
    return 1-2*((x&y).bit_count()%2)
def H(a):
    a=a[:];d=1
    while d<len(a):
        for j in range(len(a)):
            if not j&d:
                a[j],a[j|d]=a[j]+a[j|d],a[j]-a[j|d]
        d*=2
    return a
palette={12,-4,-20,-36}
for n in range(1,12,2):
    T=12-2*n
    s0=(-1)**(1^((n>>1)&1))
    if abs(T)<=6:
        assert s0*(-6*T) in palette
    S={abs(b) for b in range(-12,13) if -s0*(8*b-6*T) in palette}
    assert S==({1,3} if abs(T)==2 else {3,5,7,9})
    if abs(T)>=6:
        assert -s0*(8*(9*s0*(1 if abs(T)==6 else -1))-6*T) in palette
        assert -s0*(8*(-9*s0*(1 if abs(T)==6 else -1))-6*T) not in palette
B=H([(7-2*x.bit_count())%3-1 for x in range(32)])
C=[-B[31^y] for y in range(32)]
assert C==[9 if y.bit_count()<=1 else -3 if y.bit_count()<=3 else 1 for y in range(32)]
Z=[0,1,2,4,8,16]
# Swapping vertex 0 with each of the other five generates all basis permutations.
for j in range(1,6):
    z=Z[:];z[0],z[j]=z[j],z[0]
    for y in range(32):
        p=z[0]
        for i in range(5):
            if y>>i&1:p^=z[0]^z[i+1]
        assert C[p]==C[y]
print("The 12-term phase, signed peak palette and unordered peak-basis replay passed.")
