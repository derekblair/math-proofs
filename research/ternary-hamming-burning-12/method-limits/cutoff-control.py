from math import comb
from itertools import product

EXPECTED={0:[3,6,9],1:[4,7,10,13,16,19,22,25],2:[5,8,11,14,17]}
MINQ={0:(21,-6),1:(-51,-186),2:(21,-60)}

def offsets(e):
    floor = int(e != 0)-1
    for x,y,z in product(range(3),repeat=3):
        if x+y+z==3*int(e!=0)-e:yield (floor-x,floor+1-y,floor+2-z)

def stencil(e):
    coefs=[]
    for a,b,c in offsets(e):
        def f(k):return 27*(k+a+1)*(k+b+1)*(k+c+1)-(3*k+e+1)*(3*k+e+2)*(3*k+e+3)
        coef=(f(1)-f(0)-27,f(0));coefs.append(coef)
        for k in range(4):assert f(k)==27*k*k+coef[0]*k+coef[1]
    assert MINQ[e] in coefs
    for k1,k0 in coefs:assert k1>=MINQ[e][0] and k0>=MINQ[e][1]
    u,v=MINQ[e];assert 27*16+4*u+v>0 and 54*4+u>0

def u_tail(n):
    k,e=divmod(n,3);r=2*n//3
    U=sum(comb(n,k+a)*comb(n-k-a,k+b) for a,b,c in offsets(e) if min(k+a,k+b,k+c)>=0)
    T=sum((r-2-j)*comb(n,j)*(1<<j) for j in range(r-2))
    return U,T

for e in range(3):
    stencil(e)
    last=max(EXPECTED[e]);S=[]
    for n in range(3+e,last+4,3):
        U,T=u_tail(n)
        if U>T:S.append(n)
    assert S==EXPECTED[e]
    print('residue',e,'successes',S,'first later margin',u_tail(last+3)[0]-u_tail(last+3)[1])
print('PASS exact finite cutoff and monotone comparison polynomials')
