"""Exact epsilon-free binary NFA with 2^K+sum(block_length^b) runs."""
from collections import Counter
from itertools import product
from random import Random

def row(s,c,b):
    m=(1<<b)-1
    def choices(mask):
        free=m^mask;q=free
        while True:
            yield ('select',mask|q)
            if not q:return
            q=(q-1)&free
    if s=='start':
        return ['base0','before0',*choices(0)] if c==0 else []
    if s=='base0':
        return ['base0'] if c==0 else ['baseafter0','baseafter1']
    if s in ('baseafter0','baseafter1'):
        return ['base0'] if c==0 else []
    if s=='before0':
        return ['before0'] if c==0 else ['before1']
    if s=='before1':
        return ['before0',*choices(0)] if c==0 else []
    if isinstance(s,tuple):
        return list(choices(s[1])) if c==0 else (['after1'] if s[1]==m else [])
    if s=='after1':
        return ['after0'] if c==0 else []
    if s=='after0':
        return ['after0'] if c==0 else ['after1']
    raise AssertionError(s)

def count(w,b):
    Q=Counter({'start':1})
    for c in w:
        R=Counter()
        for s,k in Q.items():
            a=row(s,c,b);assert len(a)==len(set(a))
            for t in a:R[t]+=k
        Q=R
    return sum(Q[z]for z in ['baseafter0','baseafter1','after1'])

def decomposition(w):
    if not w or w[-1]!=1:return None
    s=0;out=[]
    for x in w:
        if x==0:s+=1
        else:
            if not s:return None
            out.append(s);s=0
    return out

def balanced(n,k,b):
    q,r=divmod(n-k,k)
    return (k-r)*q**b+r*(q+1)**b

def main():
    R=Random(196)
    exact=long=comp=0
    for b in range(2,8):
        for n in range(11):
            for w in product((0,1),repeat=n):
                s=decomposition(w)
                c=0 if s is None else 2**len(s)+sum(k**b for k in s)
                assert count(w,b)==c;exact+=1
        for _ in range(50):
            s=[R.randrange(1,25)for _ in range(R.randrange(1,12))]
            w=tuple(x for n in s for x in ((0,)*n+(1,)))
            assert count(w,b)==2**len(s)+sum(n**b for n in s);long+=1
        # Independent DP over all positive compositions, exact up to n=100.
        D={(0,0):0}
        for n in range(2,101):
            for k in range(1,1+n//2):
                values=[D[n-j-1,k-1]+j**b for j in range(1,n)
                        if (n-j-1,k-1) in D]
                D[n,k]=min(values)
                assert D[n,k]==balanced(n,k,b);comp+=1
    print(exact,"literal binary words;",long,"larger automaton counts;",comp,
          "exact all-composition versus balanced optima")
if __name__=="__main__":main()
