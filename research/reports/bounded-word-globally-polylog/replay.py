"""Literal ordinary binary NFA for weighted harmonic block costs."""
from collections import Counter
from functools import cache
from heapq import heapify,heappop,heappush
from itertools import product
from random import Random

def subsets(free):
    q=free
    while True:
        yield q
        if not q:return
        q=(q-1)&free

def automaton(a,b):
    ma=(1<<a)-1;mb=(1<<(b-1))-1;mc=(1<<b)-1
    def first(mask):
        for x in subsets(mb^mask):
            u=mask|x
            yield ('before0',u)
            if u==mb:
                for y in subsets(mc):yield ('local',y)
    @cache
    def trans(s,c):
        ans=list(T(s,c))
        assert len(ans)==len(set(ans))
        return ans
    def T(s,c):
        mode,mask=s
        if mode=='start':
            if c==0:yield ('base0',0);yield from first(0)
        elif mode=='base0':
            if c==0:yield s
            else:
                for x in subsets(ma^mask):yield ('base1',mask|x)
        elif mode=='base1':
            if c==0:yield ('base0',mask)
        elif mode=='before0':
            if c==0:yield s
            else:yield ('before1',mask)
        elif mode=='before1':
            if c==0:yield from first(mask)
        elif mode=='local':
            if c==0:
                for x in subsets(mc^mask):yield ('local',mask|x)
            elif mask==mc:yield ('after1',0)
        elif mode=='after1':
            if c==0:yield ('after0',0)
        elif mode=='after0':
            if c==0:yield s
            else:yield ('after1',0)
        else:raise AssertionError(s)
    return trans,{('after1',0),('base1',ma)}

def run(A,w):
    trans,F=A;N=Counter({('start',0):1})
    for c in w:
        K=Counter()
        for s,x in N.items():
            for z in trans(s,c):K[z]+=x
        N=K
    return sum(N[s]for s in F)

def parse(w):
    if not w or w[-1]!=1:return None
    s=0;out=[]
    for c in w:
        if c==0:s+=1
        elif s:out.append(s);s=0
        else:return None
    return out

def value(a,b,s):return len(s)**a+sum(i**(b-1)*z**b for i,z in enumerate(s,1))

def greedy(n,k,b):
    s=[1]*k
    C=[((i+1)**(b-1)*(2**b-1),i)for i in range(k)]
    heapify(C)
    for _ in range(n-2*k):
        d,i=heappop(C)
        s[i]+=1
        heappush(C,((i+1)**(b-1)*((s[i]+1)**b-s[i]**b),i))
    return sum((i+1)**(b-1)*x**b for i,x in enumerate(s))

def optimize(a,b,n):
    D={(0,0):0}
    for N in range(2,n+1):
        for k in range(1,1+N//2):
            D[N,k]=min(D[N-s-1,k-1]+k**(b-1)*s**b for s in range(1,N)
                       if (N-s-1,k-1) in D)
            assert D[N,k]==greedy(N,k,b)
    return len(D)-1

def main():
    rng=Random(926);words=long=opt=0
    for a,b in [(3,2),(4,2),(4,3),(5,3),(6,4),(7,6)]:
        A=automaton(a,b)
        for n in range(11):
            for w in product((0,1),repeat=n):
                s=parse(w)
                assert run(A,w)==(0 if s is None else value(a,b,s));words+=1
        for _ in range(30):
            s=[rng.randrange(1,25)for _ in range(rng.randrange(1,12))]
            w=tuple(c for n in s for c in ((0,)*n+(1,)))
            assert run(A,w)==value(a,b,s);long+=1
        opt+=optimize(a,b,80)
    print(words,"literal binary words;",long,"long cases;",opt,
          "weighted composition optima checked by DP and marginal-greedy")
if __name__=="__main__":main()
