from collections import Counter
from fractions import Fraction as F
from random import Random

def spread(x):
    return max(x)-min(x)

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

def interp(a,b,x):
    return tuple(u+(v-u)*x for u,v in zip(a,b))

def balanced(P,v):
    # P and v are in target-relative own coordinates (target index zero).
    s=tuple(sub(p,v) for p in P)
    vals=[min(x)+max(x) for x in s]
    if vals[0]>=0:
        p=P[0]
    elif vals[-1]<=0:
        p=P[-1]
    else:
        j=next(j for j in range(len(vals)-1) if vals[j]<=0<vals[j+1])
        a,b=s[j:j+2]
        d=sub(b,a)
        knots={F(0),F(1)}
        for r in range(len(a)):
            for q in range(r):
                if d[r]!=d[q]:
                    t=F(a[q]-a[r],d[r]-d[q])
                    if 0<t<1:
                        knots.add(t)
        knots=sorted(knots)
        def val(t):
            e=interp(a,b,t)
            return min(e)+max(e)
        t=None
        for u,w in zip(knots,knots[1:]):
            lo,hi=val(u),val(w)
            if lo<=0<=hi:
                t=u if lo==0 else u-lo*(w-u)/(hi-lo)
                break
        assert t is not None
        p=interp(P[j],P[j+1],t)
        e=sub(p,v)
        assert max(e)==-min(e)
    return p,max(map(abs,sub(p,v)))

def certificate(s,n,t):
    assert s>=1 and 0<=t<t+s+1<n
    A=lambda x:('A',t+x)
    B=lambda x:('B',t+x)
    C=lambda x:('C',t+x)
    D=lambda x:('D',t+x)
    rows=[
        (0,1,D(s),A(0)), (0,2,A(0),D(s+1)), (0,3,D(s+1),A(1)),
        (1,0,B(s+1),A(s+1)), (1,3,A(1),B(0)), (1,2,B(0),A(0)),
        (2,3,B(0),C(0)), (2,0,C(s),B(s+1)), (2,1,B(s+1),C(s+1)),
        (3,2,D(s+1),C(s+1)), (3,1,C(s+1),D(s)), (3,0,D(s),C(s)),
        (0,1,A(1),A(s+1)), (2,3,C(0),C(s)),
    ]
    paths=[
        [('D',i) for i in range(s)] + [p for i in range(n-s) for p in [('D',i+s),('A',i)]] + [('A',i) for i in range(n-s,n)],
        [p for i in range(n) for p in [('A',i),('B',i)]][::-1],
        [p for i in range(n) for p in [('B',i),('C',i)]],
        [p for i in range(n) for p in [('C',i),('D',i)]][::-1],
    ]
    v=Counter()
    for i,j,a,b in rows:
        assert paths[i].index(a)<paths[i].index(b)
        v[i,a]+=1;v[j,b]+=1;v[i,b]-=1;v[j,a]-=1
    assert all(x==0 for x in v.values())

def replay():
    r=Random(1102)
    checked=0
    for k in (3,4,8,16,32):
        for _ in range(100):
            P=[(0,*[r.randrange(-12,-2) for _ in range(k-1)])]
            for i in range(6):
                P.append((0,*[a+r.randrange(1,10) for a in P[-1][1:]]))
            v=(0,*[r.randrange(a,b+1) for a,b in zip(P[0][1:],P[-1][1:])])
            p,d=balanced(P,v)
            e=sub(p,v)
            assert max(e)==-min(e)==d
            assert spread(e)==2*d
            # The candidate beats every breakpoint of the discretized curves.
            for a,b in zip(P,P[1:]):
                for j in range(21):
                    q=interp(a,b,F(j,20))
                    assert max(map(abs,sub(q,v)))>=d
            u=(0,*[x+r.randrange(-3,4) for x in v[1:]])
            _,d2=balanced(P,u)
            dist=spread(sub(u,v))
            assert abs(d-d2)<=dist
            if d>dist:
                z=sub(p,u)
                assert min(z)<0<max(z)
            checked+=1
    for s in range(1,31):
        n=3*s+9
        for t in range(n-s-1):
            certificate(s,n,t)
    print(f'{checked} exact rational geometric cases; 1170 translated integer cancellation checks')

if __name__=='__main__':
    replay()
