from fractions import Fraction as Q
from random import Random

def w(g):
    return Q(2) if g<=Q(1,2) else 1+g+Q(1,4)/g

def cost(t,u,g):
    return max(2,Q(5,3)+t,2+u,w(g)+max(0,min(1,Q(5,3)-t)-g),w(g)+Q(2,3)-u)

assert cost(Q(33,48),Q(17,48),Q(2,3))==Q(113,48)
assert w(Q(3,4))+Q(1,4)==Q(7,3)
assert w(Q(2,3))-Q(2,3)==Q(11,8)
assert (Q(11,4)*Q(3,4)-2)==Q(1,16)
assert (Q(1,2)+Q(1,16)+Q(3,2))==Q(33,16)
S=0
# For each target and gamma, maximizing permitted thresholds minimizes
# both upper product terms, so a 2-D check suffices.
for d0 in range(17*8+1):
    delta=Q(d0,48*8)
    for g0 in range(385):
        g=Q(g0,384)
        c=cost(Q(1,3)+delta,delta,g)
        if c<=2+delta:assert delta>=Q(17,48)
        S+=1
print('exact budget-grid pairs',S,'optimum',Q(113,48),'threshold-mask costs',Q(7,3),Q(33,16))

# Independently test a fixed rational bilinear scheme, using a 1/2
# rescaling of each left input form and a compensating fixed decoder.
# Strassen's base formulas are applied recursively over prime fields.
def mul(A,B,p,rescale):
    n=len(A)
    if n==1:return [[A[0][0]*B[0][0]%p]]
    h=n//2
    def val(U,x,y):return [row[y:y+h] for row in U[x:x+h]]
    a,b,c,d=(val(A,*ij) for ij in [(0,0),(0,h),(h,0),(h,h)])
    e,f,g,j=(val(B,*ij) for ij in [(0,0),(0,h),(h,0),(h,h)])
    add=lambda X,Y,s=1:[[(x+s*y)%p for x,y in zip(R,S)] for R,S in zip(X,Y)]
    def pr(X,Y):
        if rescale:X=[[x*pow(2,-1,p)%p for x in R] for R in X]
        Z=mul(X,Y,p,rescale)
        return [[2*z%p for z in R] for R in Z] if rescale else Z
    M1=pr(add(a,d),add(e,j));M2=pr(add(c,d),e);M3=pr(a,add(f,j,-1))
    M4=pr(d,add(g,e,-1));M5=pr(add(a,b),j);M6=pr(add(c,a,-1),add(e,f))
    M7=pr(add(b,d,-1),add(g,j))
    C=add(add(add(M1,M4),M5,-1),M7); D=add(M3,M5)
    E=add(M2,M4);F=add(add(add(M1,M2,-1),M3),M6)
    return [u+v for u,v in zip(C,D)]+[u+v for u,v in zip(E,F)]
rng=Random(31287370)
P=0
for n,p in ((2,3),(4,5),(8,11),(16,17)):
    for _ in range(20):
        A=[[rng.randrange(2) for _ in range(n)] for _ in range(n)]
        B=[[rng.randrange(2) for _ in range(n)] for _ in range(n)]
        C=[[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        assert C==mul(A,B,p,True)==mul(A,B,p,False)
        P+=1
print('exact modular Boolean products with tensor recursion',P)
