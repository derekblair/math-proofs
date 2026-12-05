#!/usr/bin/env python3
"""Uniform variable-shift replay, including nonprimitive pairs."""
from itertools import product
from variable_shift_control import cubefull,gcd,isqrt,norm,power,search,times


def factors(n):
    ans={}
    p=2
    while p*p<=n:
        h=0
        while n%p==0:n//=p;h+=1
        if h:ans[p]=h
        p+=1
    if n>1:ans[n]=1
    return ans


def split_prime(p):
    assert p%4==1
    for a in range(1,isqrt(p)+1):
        b=isqrt(p-a*a)
        if a*a+b*b==p:return a,b
    raise AssertionError("Fermat two-square theorem")


def choices(p,pi):
    if p==2:return ((1,0),(1,1))
    if p%4==3:return ((1,0),)
    a,b=pi
    out=[(1,0)]
    for e in (1,2):
        out.extend((power((a,b),e),power((a,-b),e)))
    return out


def full_search(D,X,solve_row=None):
    if D*D>=X:return None,0
    ff=factors(D)
    pp=tuple(ff)
    split={p:split_prime(p)for p in pp if p%4==1}
    best=None;total=0
    for ex in product(*(range(ff[p]+1) for p in pp)):
        v={p:a for p,a in zip(pp,ex) if a}
        if any(p%4==3 and a==1 for p,a in v.items()):continue
        g=1
        for p,a in v.items():g*=p**a
        d,y=D//g,X//(g*g)
        def check(_,n):
            for p,a in v.items():
                h=2*a
                while n%p==0:
                    n//=p;h+=1
                if h<3:return False
            return True
        for s in product(*(choices(p,split.get(p)) for p in v)):
            C=(1,0)
            for a in s:C=times(C,a)
            ans,stat=search(d,y,C,check) if solve_row is None else search(d,y,C,check,solve_row)
            total+=sum(stat[:1])
            if ans is None:continue
            t=g*ans
            best=t if best is None else min(best,t)
    return best,total


if __name__=="__main__":
    for D,X in [(1,500),(2,200),(4,200),(5,400),(6,600),(8,1000),
                (9,900),(10,2000),(12,1800),(13,3000),(20,3300),
                (24,5000),(26,6000),(30,10000),(34,16000),(60,22000)]:
        ref=next((t for t in range(1,isqrt(X-D*D)+1) if cubefull(t*t+D*D)),None)
        ans,rows=full_search(D,X)
        assert ans==ref,(D,X,ans,ref)
        print(D,X,ans,rows,flush=True)
