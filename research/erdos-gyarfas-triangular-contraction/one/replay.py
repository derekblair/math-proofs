from itertools import product
def D(d):return d>=4 and d&(d-1)==0
modes=((3,1,-1),(5,2,-1),(4,2,0))
p=c=0
for d in range(4,100):
    if not D(d):continue
    for t in range(1,d+1):
        r=d-t
        if r>t+1:continue
        assert r<=t and d+t<=2*d<=d+2*t
        c+=1
for (s,j,k),x,t in product(modes,range(1,120),range(0,120)):
    if not D(x+j) or t>x-1:continue
    r=x+1-t
    if r>t+2:continue
    assert x+t<=2*x+k<=x+2*t
    assert 2*x+k+s==2*(x+j)
    p+=1
for x,t in product(range(1,120),range(0,120)):
    if not D(x+1) or t>x-1:continue
    if x+1-t>t+1:continue
    assert x+t<=2*x<=x+2*t and 2*x+2==2*(x+1)
print(f'PASS: {c} exact even-cycle and {p} exact one-residual-edge cap inequalities')
