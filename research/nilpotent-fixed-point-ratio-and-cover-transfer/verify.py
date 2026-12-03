"""Exact arithmetic replay of the sharp fixed-point-ratio examples."""
from math import factorial

def mv(a,x,p):
    return tuple(sum(y*z for y,z in zip(row,x))%p for row in a)

def mv_shift(x):
    return (0,)+tuple(x[:-1])

def exp_shift(x,t,p):
    out=list(x)
    y=x
    for j in range(1,len(x)):
        y=mv_shift(y)
        v=pow(t,j,p)*pow(factorial(j),-1,p)%p
        out=[(a+b*v)%p for a,b in zip(out,y)]
    return tuple(out)

def polynomial(roots,p):
    a=[1]
    for r in roots:
        q=[0]*(len(a)+1)
        for j,x in enumerate(a):
            q[j]=(q[j]-r*x)%p
            q[j+1]=(q[j+1]+x)%p
        a=q
    return a

def check(p,d):
    x0=(1,)+(0,)*(d-1)
    T=[exp_shift(x0,t,p) for t in range(p)]
    assert all(exp_shift(T[a],b,p)==T[(a+b)%p] for a in range(p) for b in range(p))
    factor=polynomial(list(range(d-1)),p)
    f=tuple(c*factorial(i)%p for i,c in enumerate(factor))
    assert f[-1] and len(f)==d
    value=lambda v: sum(x*y for x,y in zip(f,v))%p
    assert [t for t,v in enumerate(T) if value(v)==0]==list(range(d-1))
    # The cosets are represented by (last-functional value of v, exponent of t).
    # For g=(e0,0) a fixed coset is determined by the conjugate tested above,
    # independently of its first label. Count all p^2 cosets literally.
    cosets=[(s,t)for s in range(p)for t in range(p)]
    image=lambda s,t:((s+value(T[t]))%p,t)
    assert sum(image(s,t)==(s,t)for s,t in cosets)==p*(d-1)
    return len(cosets)

if __name__=='__main__':
    n=sum(check(p,d)for p in [3,5,7,11,13,17]for d in range(2,p))
    print('sharp transitive actions replayed over 6 primes,',n,'cosets')
    print('Petersen transfer threshold:',11*(4096*4095//2))
