"""Independent literal mask-selector binary NFA and exact level DP."""
from collections import Counter
from functools import cache
from itertools import product
from random import Random

WAIT,DONE=-1,-2
O,C,L=range(3)
CODE=[(0,0),(0,1),(1,0)]

def nfa(Q):
    r=len(Q);S=((0,()),WAIT,());pad=('pad',)
    @cache
    def token(state,c):
        (p,stack),mode=state;d=len(stack)
        if p:return ()
        if c==O:
            if d>=r:return ()
            st=(0,stack[:-1]+(True,False) if d else (False,))
        elif c==C:
            if not d or not stack[-1]:return ()
            st=(int(d==1),stack[:-1])
        else:
            if d!=r:return ()
            st=(0,stack[:-1]+(True,))
        if mode==WAIT:
            return tuple((st,a) for a in ([WAIT,(d+1,0)] if c==O else [WAIT]))
        if mode==DONE:return ((st,DONE),)
        h,m=mode;goal=(1<<Q[h-1])-1
        if d==h and c==C:return ((st,DONE),) if m==goal else ()
        if d==h and c in (O,L):
            free=goal^m;v=free;out=[]
            while True:
                out.append((st,(h,m|v)))
                if not v:break
                v=(v-1)&free
            return tuple(out)
        return ((st,mode),)
    @cache
    def edge(x,b):
        if x==pad:return ()
        parse,m,pre=x
        if x==((1,()),DONE,()):return (pad,) if b==0 else ()
        if not pre:return ((parse,m,(b,)),)
        pair=pre+(b,)
        if pair not in CODE:return ()
        return tuple((pa,mode,()) for pa,mode in token((parse,m),CODE.index(pair)))
    def count(word):
        D={S:1}
        for b in word:
            E=Counter()
            for x,w in D.items():
                ns=edge(x,b);assert len(ns)==len(set(ns))
                for z in ns:E[z]+=w
            D=E
        return D.get(((1,()),DONE,()),0)+D.get(pad,0)
    return count

def evaluate(Q,w):
    @cache
    def parse(i,d):
        if i==len(w):return None
        if d==len(Q):return (i+1,0) if w[i]==L else None
        if w[i]!=O:return None
        i+=1;k=value=0
        while i<len(w) and w[i]!=C:
            p=parse(i,d+1)
            if p is None:return
            i,v=p;k+=1;value+=v
        if i==len(w) or k==0:return None
        return i+1,value+k**Q[d]
    z=parse(0,0)
    return z[1] if z and z[0]==len(w) else 0

def recode(w,pad=0):return tuple(b for c in w for b in CODE[c])+(0,)*pad
def decode(w):
    p=len(w)%2
    if p and w[-1]:return None
    out=[]
    for i in range(0,len(w)-p,2):
        t=w[i:i+2]
        if t not in CODE:return None
        out.append(CODE.index(t))
    return out

@cache
def opt(Q,m):
    if not Q:return 0 if m==1 else None
    if m<3:return None
    m-=2;poss={i:a for i in range(1,m+1) if (a:=opt(Q[1:],i)) is not None}
    A={0:0};best=None
    for k in range(1,m+1):
        D={}
        for x,v in A.items():
            for j,a in poss.items():
                if x+j<=m:D[x+j]=min(D.get(x+j,float('inf')),v+a)
        A=D
        if not A:break
        if m in A:
            z=A[m]+k**Q[0];best=z if best is None else min(best,z)
    return best

def random_word(d,rng):
    if not d:return (L,)
    return (O,)+tuple(c for _ in range(rng.randrange(1,4)) for c in random_word(d-1,rng))+(C,)

if __name__=='__main__':
    rng=Random(5234);tested=0
    for Q in ((2,),(2,2),(3,4),(2,3,4),(5,6),(2,4,5,7)):
        f=nfa(Q);small={}
        for n in range(12):
            s=[]
            for w in product((0,1),repeat=n):
                u=decode(w);v=f(w);assert v==(evaluate(Q,u) if u is not None else 0)
                if v:s.append(v)
                tested+=1
            assert (min(s) if s else None)==opt(Q,n//2)
        for _ in range(130):
            w=random_word(len(Q),rng)
            for h in (0,1):
                assert f(recode(w,h))==evaluate(Q,w)>0
                tested+=1
        print(Q,'token minima at lengths 20,30,40:',[opt(Q,n) for n in (20,30,40)])
    Q=(2,2)
    for n in range(5,61):
        opts=[]
        for k in range(1,(n-2)//3+1):
            s,h=divmod(n-2-2*k,k)
            opts.append(k*k+(k-h)*s*s+h*(s+1)**2)
        assert opt(Q,n)==min(opts)
    print(tested,'binary weight/grammar comparisons; exact short minima and square-block formula passed')
