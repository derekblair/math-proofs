def polynomial_field(p,degree,relation):
    Q=p**degree
    def coeff(x):
        z=[]
        for _ in range(degree):
            z.append(x%p);x//=p
        return z
    V=list(map(coeff,range(Q)))
    def value(v):
        return sum((x%p)*p**i for i,x in enumerate(v))
    def add(x,y):return value([a+b for a,b in zip(V[x],V[y])])
    def neg(x):return value([-a for a in V[x]])
    def mul(x,y):
        z=[0]*(2*degree-1)
        for i,a in enumerate(V[x]):
            for j,b in enumerate(V[y]):
                z[i+j]+=a*b
        for j in range(len(z)-1,degree-1,-1):
            for i,k in enumerate(relation):
                z[j-degree+i]+=z[j]*k
        return value(z[:degree])
    return Q,add,neg,mul

def spec(Q):
    if Q==15:
        return Q,lambda x,y:(x+y)%Q,lambda x:-x%Q,lambda x,y:x*y%Q
    if Q==9:
        return polynomial_field(3,2,[2,0])
    if Q==25:
        return polynomial_field(5,2,[2,0])
    if Q==27:
        return polynomial_field(3,3,[1,1,0])
    return polynomial_field(Q,1,[0])

def allowed(Q):
    if Q==15:
        return (2,8)
    orders={3:{2},5:{2,4},9:{4,8},11:{5,10},13:{4,12},17:{16},19:{9,18},23:{11,22},25:{12,24},27:{13,26}}[Q]
    _,_,_,mul=spec(Q)
    out=[]
    for a in range(1,Q):
        b=a;d=1
        while b!=1:
            b=mul(a,b);d+=1
            assert d<=Q-1
        if d in orders:out.append(a)
    return tuple(out)

def offsets(Q):
    if Q!=15:
        return [(1,b) for b in range(Q)]+[(0,1)]
    def p(z):return [(0,0),(0,1)]+[(1,b) for b in range(z)]
    def crt(x,y):return next(i for i in range(15) if i%3==x and i%5==y)
    return [(crt(x,z),crt(y,w)) for x,y in p(3) for z,w in p(5) if (x,y,z,w)!=(0,0,0,0)]

def trace(Q,a,x,y,e,w,b):
    _,add,neg,mul=spec(Q)
    aI=next(i for i in range(1,Q) if mul(a,i)==1)
    v=(0,x,y);s=0
    yield s,e,b
    for c in w:
        assert c in (0,1,2)
        if c==1:
            e+=1-2*s
        if c==2:
            b=add(mul(a,b),v[e]) if s==0 else mul(aI,add(b,neg(v[e])))
        s=1-s
        assert 0<=e<=2
        yield s,e,b
