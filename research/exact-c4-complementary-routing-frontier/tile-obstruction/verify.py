from fractions import Fraction as Q
from random import Random

def W(*dims):
    x,y,z=sorted(dims,reverse=True)
    if z*(x+y)<=x*y: return x+y
    return (x*y+x*z+y*z)**2/(4*x*y*z)

a=Q(44018350940988,10**14); beta=1-a; n=1-a/2
err=Q(1,10**11)
assert abs(W(n,beta,beta)-(1+a))<err
q=0
for i in range(191):
    b=beta*i/190
    l=min(n,a+b)
    for j in range(191):
        d=beta*j/190
        v=W(l,b,d)
        assert v>=a+max(b,d)-err
        assert v>=1+a-2*beta+b+d-err
        q+=1
print(q,'exact-rational shape inequalities PASS')

for g,B in [(5,2),(8,3),(12,4),(23,5)]:
    H=range(g*B)
    J=B*B
    mask=[]
    for i in range(g):
        for j in range(J):
            count=[0]*len(H)
            for t in range(B):
                k=(i+t)%g
                for z in range(k*B,(k+1)*B):
                    count[z]+=1
            assert sum(count)==B*B and max(count)==1
            mask.append(count)
    assert all(sum(row[z] for row in mask)==B**3 for z in H)
print('four literal weak paths and column degrees PASS')
a=Q(43,100)
assert Q(104,1000)+(2*a-1)+2*Q(47,100)==Q(904,1000)
assert Q(104,1000)+Q(47,100)==Q(574,1000)
print('finite quotient exponent computation PASS')
