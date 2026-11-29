from itertools import combinations
# Laurent polynomials over four independent symbols (t,a,b,v).
def var(i):
    return {(i,0):1}
def add(*xs):
    d={}
    for x in xs:
        for k,v in x.items():d[k]=d.get(k,0)+v
    return {k:v for k,v in d.items() if v}
def sc(s,x):
    return {k:s*v for k,v in x.items()}
def powL(h,x):
    return {(i,k+h):v for (i,k),v in x.items()}
def canon(x):
    z=sorted(x.items()); assert z
    m=min(k for (i,k),v in z); s=z[0][1]
    return tuple(((i,k-m),v if s>0 else -v) for (i,k),v in z)

t,a,b,v=[var(i) for i in range(4)]
w='01012012101021020121021010201201'
g=lambda x:add(powL(1,x),a)
kinv=lambda x:powL(-1,add(x,sc(-1,b)))
s=i=j=0; y=v; p=[]
for c in w:
    p.append(((s,i,j),y))
    if c=='1':
        if (s,i,j)==(0,0,1):y=add(y,t)
        if (s,i,j)==(1,1,1):y=add(y,sc(-1,t))
        if (s,i)==(1,0):y=add(powL(1,y),a if j==0 else b)
        if (s,i)==(0,1):y=powL(-1,add(y,sc(-1,a if j==0 else b)))
        i=1-i
    if c=='2':
        j+=1-2*s
        assert j in (0,1)
    s=1-s
assert ((s,i,j),y)==p[0]
obs={canon(add(a,sc(-1,b))) for (u,a),(w,b) in combinations(p,2) if u==w}
d=add(g(v),sc(-1,v)); lt=powL(1,t); l2t=powL(2,t); ld=powL(1,d)
ref=[t,add(t,sc(-1,lt)),add(t,lt),add(t,sc(-1,lt),l2t,sc(-1,ld)),
     add(t,sc(-1,lt),d),add(t,sc(-1,lt),sc(-1,ld)),add(t,l2t,sc(-1,ld)),
     add(t,d),add(t,sc(-1,ld)),add(lt,sc(-1,d)),d]
assert obs=={canon(x) for x in ref}
print('PASS: formal affine closure, exact list of 11 collision values up to signed Laurent shift')
def anti(x):
    return add({(i,k):v for (i,k),v in x.items() if i},
               {(0,0):sum((-1 if k%2 else 1)*v for (i,k),v in x.items() if not i)})
# Independently replay the anti-eigenvalue tape with Lt=-t relation.
s=i=j=0; y=v; P=[]
for c in '1020121021010102':
    P.append(((s,i,j),y))
    if c=='1':
        if s==0 and i==0 and j==1:y=add(y,t)
        if s==1 and i==1 and j==1:y=add(y,sc(-1,t))
        if i!=s:
            op=a if j==0 else b
            y=add(powL(1,y),op) if s==1 else powL(-1,add(y,sc(-1,op)))
        i=1-i
    elif c=='2':
        j+=1-2*s
        assert j in (0,1)
    s=1-s
    y=anti(y)
assert ((s,i,j),y)==P[0]
# Reduce general signed Laurent shift modulo Lt=-t as well:
def ca(x):
    z=list(x)
    if any(i and k for i,k in z):
        start=min(k for i,k in z if i)
        return canon(anti(powL(-start,x)))
    return canon(x)
gamma=add(powL(1,v),b,sc(-1,v))
assert {ca(add(x,sc(-1,y))) for (u,x),(w,y) in combinations(P,2) if u==w}=={ca(t),ca(gamma),ca(add(gamma,sc(-1,t)))}
print('PASS: anti-gap affine closure, all collision values reduce to t, Gamma, Gamma-t')
