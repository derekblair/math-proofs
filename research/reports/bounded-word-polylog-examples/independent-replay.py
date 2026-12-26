"""Independent literal binary mask NFA count, plus exact optimized integer and rational-child arithmetic."""
from collections import Counter
from itertools import product
from functools import cache
from math import log2

def machine(q):
    full=(1<<q)-1;start=('start',);final={'D0','B0'}
    def mark(m):
        free=full^m;s=free
        while True:
            yield ('M',m|s),1
            if not s:break
            s=(s-1)&free
    @cache
    def wtstep(x,a):
        if x==start:
            return (('B1',1),('W1',1),*mark(0)) if a==0 else ()
        if isinstance(x,tuple):
            m=x[1]
            return tuple(mark(m)) if a==0 else (('D0',1),) if m==full else ()
        s,t=x
        if t=='0':
            if a==1:return ()
            return ((s+'1',1),*mark(0)) if s=='W' else ((s+'1',1),)
        if a==0:return ((x,1),)
        return ((s+'0',int(s=='B')+1),)
    @cache
    def step(x,a):
        ans=tuple((z,j) for z,m in wtstep(x[0],a) for j in range(m))
        assert len(ans)==len(set(ans))
        return ans
    def value(w):
        C={(start,0):1}
        for a in w:
            D=Counter()
            for x,m in C.items():
                for y in step(x,a):D[y]+=m
            C=D
        return sum(m for (s,j),m in C.items() if s in final)
    return value

def independent_value(w,b):
    if not w or w[-1]!=1:return 0
    X=[];c=0
    for a in w:
        if a==0:c+=1
        elif not c:return 0
        else:X.append(c);c=0
    return 2**len(X)+sum(s**b for s in X)

def balanced_sum(total,k,b):
    a,r=divmod(total,k)
    return (k-r)*a**b+r*(a+1)**b

def exact_integer(n,b):
    if n<2:return None
    best=1+(n-1)**b+1;ks=[]
    for k in range(1,n//2+1):
        if (1<<k)>best:break
        value=(1<<k)+balanced_sum(n-k,k,b)
        if value<best:best=value;ks=[k]
        elif value==best:ks.append(k)
    assert ks
    return best,ks

def exact_outer(g,n):
    D={0:0};best=None
    for k in range(1,n+1):
        T={}
        for i,v in D.items():
            for s in range(1,n-i):
                x=g(s)
                if x is not None:
                    j=i+s+1;z=x+v
                    if j not in T or z<T[j]:T[j]=z
        if not T:break
        if n in T:
            v=T[n]+2**k
            best=v if best is None else min(best,v)
        D=T
    return best

@cache
def square_child(bits):
    m=bits//2
    z=[k*k+balanced_sum(m-2-2*k,k,2) for k in range(1,(m-2)//3+1)]
    return min(z) if z else None

if __name__=='__main__':
    tests=0
    for b in (2,3,4,6):
        A=machine(b)
        for n in range(13):
            S=[]
            for w in product((0,1),repeat=n):
                c=A(w)
                assert c==independent_value(w,b)
                if c:S.append(c)
                tests+=1
            assert (min(S) if S else None)==(exact_integer(n,b)[0] if n>=2 else None)
        for n in range(2,41):assert exact_outer(lambda s:s**b,n)==exact_integer(n,b)[0]
        for n in (10**4,10**8,10**16,10**24):
            f,ks=exact_integer(n,b)
            t=log2(n);h=b*t-b*log2(t);k0=h+log2(b-1)-b*log2(b)
            print('b,n,K,center offset:',b,n,ks,tuple(round(k-k0,6) for k in ks))
    print('rational q=(2,2) child wrapper exact small token minima:',[exact_outer(square_child,n) for n in (11,22,44,88,176)])
    print(tests,'literal binary NFA vs independent score tests; plus exact minima and scaling')
