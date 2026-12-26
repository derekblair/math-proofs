from collections import Counter
from itertools import combinations, product
from fractions import Fraction as F

def dot(x,y):return (x&y).bit_count()%2
def rank(A):
    V={0}
    for a in A:V|={x^a for x in V}
    return len(V).bit_length()-1

# Fixed-schedule sharp discrepancy, not a cryptographic test.
ck=0
n=3
for i,j in product(range(3),repeat=2):
 for A in product(range(1<<n),repeat=i):
  for B in product(range(1<<n),repeat=j):
    P=Counter(tuple(dot(a,x) for a in A+B) for x in range(1<<n))
    Q=Counter(tuple(dot(a,x) for a in A)+b
              for x in range(1<<n) for b in product(range(2),repeat=j))
    V=sum(abs(F(P[z],1<<n)-F(Q[z],1<<(n+j))) for z in P.keys()|Q.keys())/2
    assert V==1-F(2)**(rank(A+B)-rank(A)-j)
    ck+=1
print('sharp fixed-schedule discrepancy profiles',ck)

# A Test is followed by an adaptive opening selected using the actual
# presented test value; then another Test and another adaptive probe.
# Gate before evaluating a requested row. Compare all literal histories.
def path(x,fake,p,v):
    B=(1,);A=()
    z=dot(B[0],x) if fake is None else fake&1
    # branch address depends on shown Test value
    a=(p+v*z)%8
    if rank((a,)+B)==rank((a,))+len(B): A=(a,); w=dot(a,x)
    else: w=-1
    b=(p*v + (w+1)*5 + 3*z)%8
    if rank(A+B+(b,))==rank(A)+len(B)+1:
        B+=(b,); y=dot(b,x) if fake is None else fake>>1
    else:y=-1
    a2=(v+w+3*y+z)%8
    if rank(A+(a2,)+B)==rank(A+(a2,))+len(B):w2=dot(a2,x)
    else:w2=-1
    return z,a,w,b,y,a2,w2

for p,v in product(range(8),repeat=2):
    R=Counter(path(x,None,p,v) for x in range(8) for _ in range(4))
    S=Counter(path(x,g,p,v) for x in range(8) for g in range(4))
    assert R==S
print('interleaved adaptive policies',64,'exact path instances',2*64*32)

# Any h surviving authorities; relative block support vs projected ranks.
from random import Random
rnd=Random(892)
checks=0
for _ in range(180):
    blocks=4; bits=8
    A=tuple(rnd.randrange(1<<bits) for _ in range(rnd.randrange(3)))
    B=tuple(rnd.randrange(1<<bits) for _ in range(rnd.randrange(1,3)))
    def trans(rows):
        S=[0]
        for a in rows:S+=[x^a for x in S]
        return S
    def wt(x): return sum(((x>>(2*j))&3)!=0 for j in range(blocks))
    d=min(wt(x^y) for x in trans(A) for y in trans(B)[1:])
    for h in range(1,blocks+1):
        good=True
        for H in combinations(range(blocks),h):
            m=sum(3<<(2*i) for i in H)
            good &= rank(tuple(x&m for x in A+B)) == rank(tuple(x&m for x in A))+len(B)
        assert good==(d>blocks-h)
        checks+=1
print('relative block distance comparisons',checks)

# F_7 exact one-cell-per-authority nested Vandermonde controls.
def rr(A,q=7):
    reg={}
    for u in A:
        v=list(u)
        for j,x in enumerate(v):
            if not x:continue
            if j not in reg:
                inv=pow(x,-1,q)
                reg[j]=[inv*y%q for y in v]
                break
            v=[(y-x*z)%q for y,z in zip(v,reg[j])]
    return len(reg)
ct=0
for N in range(2,8):
 for h in range(1,N+1):
  for p in range(h+1):
   t=h-p
   for H in combinations(range(N),h):
    V=[[pow(x,i,7) for x in H] for i in range(h)]
    assert rr(V)==h and rr(V[:p])==p and rr(V)-rr(V[:p])==t
    ct+=1
print('exact nested Vandermonde capacity endpoints',ct)

# Exact adaptive likelihood ratio, including nonconstant defect paths.
for p,v in product(range(8),repeat=2):
    def unchecked(x,fake):
        z=dot(1,x) if fake is None else fake&1
        a=(p+v*z)%8; w=dot(a,x)
        b=(p*v+(w+1)*5+3*z)%8
        y=dot(b,x) if fake is None else fake>>1
        a2=(v+w+3*y+z)%8; w2=dot(a2,x)
        return z,a,w,b,y,a2,w2
    R=Counter(unchecked(x,None) for x in range(8) for _ in range(4))
    S=Counter(unchecked(x,f) for x in range(8) for f in range(4))
    assert R.keys() <= S.keys()
    tv=F(sum(abs(R[t]-S[t]) for t in S),64)
    expect=F(0)
    for t,r in R.items():
        _,a,_,b,_,a2,_=t
        d=rank((a,a2))+2-rank((a,a2,1,b))
        assert (1<<d)*S[t]==r
        expect+=F(r,32*(1<<d))
    assert tv==1-expect
print('exact unguarded adaptive likelihood-ratio controls',64)
