#!/usr/bin/env python3
"""Symbolic forced moment maps along a repeated column, with exact exceptions."""
from fractions import Fraction as Q
from math import comb, lcm, gcd
from importlib import import_module

g=import_module("moments")
bl=import_module("balanced-transport")


def norm(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return tuple(a)


def plus(a,b):
    c=[Q(0)]*max(len(a),len(b))
    for i,v in enumerate(a):c[i]+=v
    for i,v in enumerate(b):c[i]+=v
    return norm(c)


def neg(a):return tuple(-u for u in a)


def mul(a,b):
    if not a or not b:return ()
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return norm(c)


def divide(a,b):
    if not b:raise ZeroDivisionError
    if len(a)<len(b):return (),a
    C=[Q(0)]*(len(a)-len(b)+1)
    d=list(a)
    for i in reversed(range(len(C))):
        z=d[i+len(b)-1]/b[-1]
        C[i]=z
        for j,w in enumerate(b):d[i+j]-=z*w
    return norm(C),norm(d)


def quot(a,b):
    q,r=divide(a,b)
    assert not r
    return q


def gcd_poly(a,b):
    while b:
        _,r=divide(a,b)
        a,b=b,r
    return tuple(u/a[-1] for u in a) if a else ()


class F:
    def __new__(cls,x=0,den=None):
        if isinstance(x,cls):return x
        self=super().__new__(cls)
        a=norm(map(Q,x if isinstance(x,(tuple,list)) else (x,)))
        b=(Q(1),) if den is None else norm(map(Q,den))
        if not b:raise ZeroDivisionError
        if not a:
            self.a,self.b=(),(Q(1),)
        else:
            d=gcd_poly(a,b)
            a,b=quot(a,d),quot(b,d)
            v=b[-1]
            self.a,self.b=tuple(x/v for x in a),tuple(x/v for x in b)
        return self
    def __bool__(self):return bool(self.a)
    def __neg__(self):return F(neg(self.a),self.b)
    def __add__(self,o):
        o=F(o)
        return F(plus(mul(self.a,o.b),mul(self.b,o.a)),mul(self.b,o.b))
    __radd__=__add__
    def __mul__(self,o):
        o=F(o)
        return F(mul(self.a,o.a),mul(self.b,o.b))
    __rmul__=__mul__
    def __sub__(self,o):return self+-F(o)
    def __rsub__(self,o):return F(o)+-self
    def __truediv__(self,o):
        o=F(o)
        return F(mul(self.a,o.b),mul(self.b,o.a))


def primitive(a):
    m=lcm(*(u.denominator for u in a))
    d=[int(u*m) for u in a]
    k=gcd(*d)
    return tuple(v//k for v in d) if k else ()


def exact_horner(a,n):
    v=0
    for c in reversed(a):v=v*n+c
    return v


def sign(v):return (v>0)-(v<0)


def ranges(a,l,r):
    """Sign ranges for a fixed-degree polynomial on a consecutive integer interval."""
    if r<l:return []
    if len(a)<=1 or l==r:return [(l,r,sign(exact_horner(a,l)))]
    d=tuple(sum(a[j]*comb(j,i) for j in range(i+1,len(a)))
            for i in range(len(a)-1))
    monotone=ranges(d,l,r-1)
    out=[]
    def first(u,v,criterion):
        while u<v:
            m=(u+v)//2
            if criterion(m):v=m
            else:u=m+1
        return u
    def record(a,b,s):
        if a>b:return
        if out and out[-1][1]+1==a and out[-1][2]==s:
            out[-1]=(out[-1][0],b,s)
        else:out.append((a,b,s))
    cur=l
    for x,y,s in monotone:
        u,v=max(cur,x),y+1
        if u>v:continue
        cur=v+1
        if not s:
            record(u,v,sign(exact_horner(a,u)))
        else:
            j=first(u,v+1,lambda i:s*exact_horner(a,i)>=0)
            k=first(j,v+1,lambda i:s*exact_horner(a,i)>0)
            record(u,j-1,-s);record(j,k-1,0);record(k,v,s)
    assert out and out[0][0]==l and out[-1][1]==r
    return out


def symbolic(rows,N,anchors,count):
    piv={}; witness=[]
    for a,right in rows:
        v={j:F(c) for j,c in a.items() if c}
        rhs=[F(int(right is not None and i==right)) for i in range(count)]
        while v:
            j=min(v)
            if j not in piv:
                co=v[j]
                witness.append(primitive(co.a))
                piv[j]=({l:c/co for l,c in v.items()},[x/co for x in rhs])
                break
            row,old=piv[j];co=v[j]
            rhs=[x-co*y for x,y in zip(rhs,old)]
            for l,c in row.items():
                z=v.get(l,F(0))-co*c
                if z:v[l]=z
                else:v.pop(l,None)
    form={}
    for j in reversed(range(N)):
        if j not in piv:
            form[j]=([F(0)]*count,{j:F(1)})
            continue
        row,rhs=piv[j]; free={}
        for l,co in row.items():
            if j==l:continue
            known,variables=form[l]
            rhs=[x-co*y for x,y in zip(rhs,known)]
            for k,c in variables.items():
                z=free.get(k,F(0))-co*c
                if z:free[k]=z
                else:free.pop(k,None)
        form[j]=(rhs,free)
    if any(form[j][1] for j in anchors):
        raise g.Unforced("not generically forced along this segment")
    return [form[j][0] for j in anchors],tuple(witness)


def pencil(T,b,j,x):
    # X=1 is the first shift in the block; beta=b + X a_j.
    rows=[]
    for h,col,next_cols in T.euler:
        for i,v in enumerate(b):
            row={col:F((h[i]-v,-T.A[j][i]))}
            for l,c in enumerate(next_cols):
                row[c]=row.get(c,F(0))+T.A[l][i]*x[l]
            rows.append((row,None))
    rows.extend(({T.U[g.plus(h,T.A[j])]:1},i) for i,h in enumerate(T.read))
    mat,witness=symbolic(rows,len(T.vars),T.anchors,len(T.read))
    denom=(Q(1),)
    for row in mat:
        for a in row:
            d=gcd_poly(denom,a.b)
            denom=mul(denom,quot(a.b,d))
    nums=[[mul(a.a,quot(denom,a.b)) for a in row] for row in mat]
    h=lcm(*(x.denominator for o in (denom,*[a for row in nums for a in row]) for x in o))
    def scale(a):return tuple(int(h*x) for x in a)
    den=scale(denom);N=[[scale(a) for a in row] for row in nums]
    k=gcd(*den,*[v for row in N for a in row for v in a])
    return [[tuple(t//k for t in a) for a in row] for row in N],tuple(t//k for t in den),witness


def replay():
    import random
    rng=random.Random(73151);n=0
    for d in range(7):
        for _ in range(41):
            a=norm(rng.randrange(-10,11) for i in range(d+1))
            got=ranges(a,-80,80)
            assert [(k,x) for l,r,x in got for k in range(l,r+1)]==[
                (i,sign(exact_horner(a,i))) for i in range(-80,81)]
            n+=1
    T=g.Transport(((0,1),(1,1)),1)
    x=(2,3)
    P,D,W=pencil(T,(0,0),0,x)
    from math import factorial
    exact=exception=0
    for i in range(1,13):
        M,d=bl.step(T,(0,i),0,x)
        old=tuple(Q(2**(i-1-b),factorial(i-1-b)) if a==0 and b<=i-1 else Q(0)
                  for a,b in T.read)
        base=tuple(sum(v*u for v,u in zip(row,old))/d for row in M)
        if any(not exact_horner(z,i) for z in (*W,D)):
            exception+=1
            continue
        nxt=tuple(sum(u*exact_horner(a,i) for u,a in zip(old,row))/exact_horner(D,i)
                  for row in P)
        assert nxt==base
        exact+=1
    assert exact>0 and exception>0
    print(n,"exact sign partitions;",exact,"exact pencil instantiations and",exception,"pole exceptions")

if __name__=="__main__":
    replay()
