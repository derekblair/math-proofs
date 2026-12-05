def margin(i,j,p,q):
    w=0
    for k in range(min(i//p,j//q)+1):
        v=(i-p*k+1)*(j-q*k+1)
        vn=max(0,i-p*(k+1)+1)*max(0,j-q*(k+1)+1)
        d=v-vn
        w+=600*k*d+9*d*(d-1)
    return 50*(i+1)*(j+1)*(i+j)-w
from math import comb
def coeff(fn,a,b):
    return sum((-1)**(a+b-i-j)*comb(a,i)*comb(b,j)*fn(i,j) for i in range(a+1) for j in range(b+1))

def dimseg(i,j,p,q,k):
    return max(0,i-p*k+1)*max(0,j-q*k+1)
def direct(i,j,p,q):
    return 50*(i+1)*(j+1)*(i+j)-sum(
        600*k*d+9*d*(d-1)
        for k in range(min(i//p,j//q)+1)
        for d in [dimseg(i,j,p,q,k)-dimseg(i,j,p,q,k+1)])
keys=[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)]
checked=0
for p,q in [(3,4),(3,5),(4,5)]:
 for orient in [0,1]:
  for fixed in range(p if orient==0 else q):
   fn=(lambda k,b:margin(p*k+fixed,q*k+b,p,q)) if orient==0 else (lambda k,a:margin(p*k+a,q*k+fixed,p,q))
   cc={ij:coeff(fn,*ij) for ij in keys}
   if orient==0:
    assert all(c>=0 for c in cc.values())
    assert cc[1,0]>0 and cc[0,1]>0 and (cc[0,0]>0 or fixed==0)
   else:
    c=lambda i,j:cc[i,j]
    A,B,C=c(1,2)//2,-c(2,1)//2,c(3,0)//6
    assert c(1,2)==2*A and c(2,1)==-2*B and c(3,0)==6*C
    assert A>0 and C>0 and B*B<4*A*C
    assert c(1,1)-A+B>=0 and c(2,0)-3*C>=0
    assert c(1,0)*2-c(2,0)+4*C>0
    assert cc[0,1]>0 and (cc[0,0]>0 or fixed==0)
    assert all(c(*ij)>=0 for ij in [(0,0),(0,1),(0,2)])
   for k in range(16):
    for a in range(23):
     m=fn(k,a)
     assert m==sum(v*comb(k,i)*comb(a,j) for (i,j),v in cc.items())
     assert m>0 or (k==0 and a==0 and fixed==0)
     checked+=1
def rank(M,P):
    M=[w[:] for w in M]; i=0
    for j in range(len(M[0])):
        t=next((x for x in range(i,len(M)) if M[x][j]%P),None)
        if t is None: continue
        M[i],M[t]=M[t],M[i]; inv=pow(M[i][j]%P,-1,P)
        for u in range(i+1,len(M)):
            fac=M[u][j]*inv%P
            for v in range(j,len(M[u])): M[u][v]=(M[u][v]-fac*M[i][v])%P
        i+=1
    return i
def binom_f(x,u,P):
    a=1
    for k in range(u):a=a*(x-k)*pow(k+1,-1,P)%P
    return a
jetcases=0
for p,q in [(3,4),(3,5),(4,5)]:
 for i in range(1,8):
  for j in range(1,8):
   d=range(min(i//p,j//q)+1)
   js=[(u,k) for k in d for u in range(dimseg(i,j,p,q,k)-dimseg(i,j,p,q,k+1))]
   for P in [101]:
    M=[[comb(a,k)*binom_f((b-q*(a-k)*pow(p,-1,P))%P,u,P)%P
            for u,k in js] for a in range(i+1) for b in range(j+1)]
    assert rank(M,P)==len(M)==len(js)
   jetcases+=1
print(dict(residualFamilies=24, coefficientReconstructionChecks=checked, exactJetRankCases=jetcases))
