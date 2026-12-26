from collections import defaultdict
from itertools import product
def comp(n,k):
    if k==1:
        yield (n,)
    else:
        for a in range(n+1):
            for b in comp(n-a,k-1):
                yield (a,)+b
def mom(v):return (v[1]+2*v[2])%3
def feasible(p,q,r):
    p0,p1,p2=p;q0,q1,q2=q;r0,r1,r2=r
    if sum(p)!=sum(q) or sum(q)!=sum(r) or (mom(p)-mom(q)-mom(r))%3:return False
    raw=(p0-p2+q0-q1+r0-r1,p0-p2+q0+2*q1-2*r0-r1,
         p0+2*p2-2*q0-q1+r0+2*r1,-p0-2*p2+2*q0+q1-r0+r1,
         -p0+p2-q0+q1+2*r0+r1,2*p0+3*p1+p2-q0-2*q1-r0-2*r1)
    assert all(z%3==0 for z in raw)
    A,B,C,D,E,F=map(lambda z:z//3,raw)
    u=max(0,-A,-F);v=max(0,-B,-D)
    if u+v>min(C,E,p2):return False
    z=(A+u,B+v,C-u-v,D+v,E-u-v,F+u,p2-u-v,u,v)
    assert min(z)>=0 and projection(z)==(p,q,r)
    return True
def projection(z):
    return (tuple(sum(z[3*i+j] for j in range(3)) for i in range(3)),
            tuple(sum(z[3*i+j] for i in range(3)) for j in range(3)),
            tuple(sum(z[3*i+j] for i in range(3) for j in range(3) if (i-j)%3==h) for h in range(3)))
total=0;shapes=set()
for n in range(9):
    seen={projection(z) for z in comp(n,9)}
    W=list(comp(n,3))
    for p,q in product(W,repeat=2):
        good=[]
        for r in W:
            assert feasible(p,q,r)==((p,q,r) in seen)
            if feasible(p,q,r):good.append(r[:2])
            total+=1
        if len(good)>1:shapes.add((n,tuple(good)))
def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def hull(points):
    p=sorted(set(points))
    if len(p)<2:return p
    def half(p):
        h=[]
        for x in p:
            while len(h)>1 and cross(h[-2],h[-1],x)<=0:h.pop()
            h.append(x)
        return h
    return half(p)[:-1]+half(p[::-1])[:-1]
def inside(H,p):
    return all(cross(a,b,p)>=0 for a,b in zip(H,H[1:]+H[:1]))
for n,A in sorted(shapes):
    for m,B in sorted(shapes):
        if n+m>12:continue
        S={(x+u,y+v) for (x,y),(u,v) in product(A,B)}; H=hull(S)
        if len(H)<3:continue
        i,j=next(iter(S));phase=(2*i+j)%3
        gap=next(((x,y) for x,y,z in comp(n+m,3) if (2*x+y)%3==phase and (x,y) not in S and inside(H,(x,y))),None)
        if gap is not None:
            print('Minkowski gap:',n,m,A,B,gap)
            print('PASS',total,'marginal triples');exit()
print('No small Minkowski gap; PASS',total)
