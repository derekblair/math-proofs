from fractions import Fraction as F
from itertools import combinations
from random import Random

def negative(M):
    n=len(M)
    for i in range(n):
        if M[i][i]<0:
            return [F(k==i) for k in range(n)]
    p=next((i for i in range(n) if M[i][i]>0),None)
    if p is None:
        for i in range(n):
            for j in range(i):
                if M[i][j]:
                    return [F(1) if k==i else F(-1 if M[i][j]>0 else 1) if k==j else F(0) for k in range(n)]
        return None
    ix=[i for i in range(n) if i!=p]
    a=M[p][p]
    w=negative([[M[i][j]-M[i][p]*M[p][j]/a for j in ix] for i in ix])
    if w is None:return None
    y=[F(0)]*n
    for i,t in zip(ix,w):y[i]=t
    y[p]=-sum(M[p][i]*y[i] for i in ix)/a
    return y

def det(M):
    A=[[F(x) for x in row] for row in M]; val=F(1)
    for i in range(len(A)):
        j=next((j for j in range(i,len(A)) if A[j][i]),None)
        if j is None:return 0
        if i!=j:A[i],A[j]=A[j],A[i];val=-val
        val*=A[i][i]
        for j in range(i+1,len(A)):
            q=A[j][i]/A[i][i]
            for k in range(i+1,len(A)):A[j][k]-=q*A[i][k]
    return val

def scan(n,E,D,h,brute=False):
    tau=h*h/(32*D)
    L=[[F(0) for j in range(n)] for i in range(n)]
    for i,j in E:L[i][j]=L[j][i]=-1;L[i][i]+=1;L[j][j]+=1
    for i in range(n):L[i][i]-=tau
    M=[[L[i][j]-L[i][-1]-L[-1][j]+L[-1][-1] for j in range(n-1)]for i in range(n-1)]
    w=negative(M)
    if brute:
        minors=all(det([[M[i][j] for j in I]for i in I])>=0 for e in range(n) for I in combinations(range(n-1),e))
        assert minors==(w is None)
    def ecut(S):return sum((i in S)!=(j in S) for i,j in E)
    if w is None:
        for k in range(1,n//2+1):
            assert all(ecut(set(I))>=tau*k/2 for I in combinations(range(n),k))
        return 1
    assert sum(w[i]*M[i][j]*w[j] for i in range(n-1) for j in range(n-1))<0
    f=w+[-sum(w)]
    t=sorted(f)[n//2]
    for sign in (1,-1):
        z=[max(0,sign*(x-t)) for x in f]
        for q in set(z)-{0}:
            I={i for i,x in enumerate(z) if x>=q}
            assert len(I)<=n//2
            if ecut(I)<h*len(I)/4:return 0
    raise AssertionError('no Cheeger witness')

R=Random(4860)
c=[0,0]
for n in range(2,11):
    for t in range(59):
        E=[(i,j) for i,j in combinations(range(n),2) if R.randrange(1+(t%6))==0]
        if t%5==0:E=[(i,j) for i,j in E if (i<n//2)==(j<n//2)]
        deg=[sum(i in e for e in E) for i in range(n)]
        c[scan(n,E,max(3,*deg),F(t%4+1,t%7+1),n<=7)]+=1
print('Exact cut witnesses:',c[0],'spectral certificates:',c[1])
for d in [2**k for k in range(1,9)]:
    for j in range(9):
        for q in range(0,(j+2)*d-1,2):
            x=q//2; D=d//2; k=max(0,(x-(d-1)+D-1)//D);rem=x-k*D
            assert 0<=k<=j and 0<=rem<d
            selected=sum(1<<i for i in range(d.bit_length()-1) if rem>>i&1)
            assert 2*(selected+k*D)==q
print('Exact binary arc choices and duplicated largest arcs: PASS')
