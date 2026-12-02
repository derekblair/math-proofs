"""Independent arithmetic, exact small counts, and attained-minimum constructions."""
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path
from random import Random
from importlib.util import module_from_spec, spec_from_file_location

sibling=Path(__file__).resolve().parent.parent/'quartic-total-domination'/'replay-total-domination.py'
spec=spec_from_file_location("cycles",sibling); C=module_from_spec(spec); spec.loader.exec_module(C)
edge=C.key
ring=C.cycle_edges
adj=C.adjacency
cycles_of=C.cycles_of

def blue_count(n,k):
    if not k:return 0
    c=[1]
    for _ in range(k):
        y=[0]*(len(c)+2)
        for i,x in enumerate(c):
            y[i]+=x;y[i+1]+=x;y[i+2]+=x
        c=y
    return Fraction(n,k)*c[n-k] if n-k<len(c) else 0

def red_count(n,k):
    return Fraction(n,n-k)*comb(n-k,k) if 2*k<=n else 0

def verify_gap_counts():
    total=0
    for n in range(3,18):
        F=(1<<n)-1
        red=Counter();blue=Counter()
        for s in range(F+1):
            prev=(s>>1)|((s&1)<<(n-1))
            nxt=((s<<1)&F)|(s>>(n-1))
            k=s.bit_count()
            if not s&nxt:red[k]+=1
            if s|prev|nxt==F:blue[k]+=1
        for k in range(n+1):
            assert (red[k],blue[k])==(red_count(n,k),blue_count(n,k))
        total+=F+1
    print(total,'literal subsets match the two cyclic counts')
    for n in range(5,100):
        for k in range(n//2):
            ratio=Fraction(red_count(n,k+1),comb(n,k+1))/Fraction(red_count(n,k),comb(n,k))
            assert ratio==Fraction((n-2*k)*(n-2*k-1),(n-k)*(n-k-1))>=Fraction(1,n*n)
    for (a,d,s,u,direction) in [(1813,5000,14,3,+1),(2361,5000,6,5,-1)]:
        A=s*(s*s+s*u+u*u)
        assert A**a*(d-a)**(2*(d-a))*u**d < s**d*(d-2*a)**(d-2*a)*d**d*u**(3*a)
        assert direction*(A*(d-2*a)**2-u**3*(d-a)**2)>0
    assert 8**8*12**24>2**2*5**5*4**4*20**20
    print('exact derivative/endpoint signs, interior positive exponent, and deletion ratios agree')

def attain(g,h,m):
    assert h%6==0 and h>=g+2
    L=6*h+6;n=m*L
    nverts=list(range(n))
    blue=set()
    fixed=set()
    S=set()
    for j in range(m):
        k=j*L
        blue |= ring(list(range(k,k+L)))
        fixed |= {edge(k+a,k+b) for a,b in ((0,h),(2*h+4,3*h+4),(4*h+2,5*h+2))}
        S |= {k+x for x in range(3,L,3)}|{k+1,k+L-1}
    assert len(S)==m*(L//3+1)
    assert len({x for e in fixed for x in e})==len(fixed)*2
    assert not any(a in S and b in S for a,b in fixed)
    assert not any(any(cycles_of(adj(fixed,blue,n),v)) for v in range(2,g))
    protected={x for e in fixed for x in e}
    blocks=[list(p) for p in sorted(fixed)]+[[x] for x in nverts if x not in protected]
    one=[b for b in blocks if S.intersection(b)]
    zero=[b for b in blocks if not S.intersection(b)]
    assert len(one)==len(S) and len(zero)>=len(one)
    rng=Random(932114+g)
    rng.shuffle(one);rng.shuffle(zero)
    red=sum([a+b for a,b in zip(one,zero)]+zero[len(one):],[])
    assert sorted(red)==nverts
    changes=Counter()
    while True:
        E=ring(red); A=adj(E,blue,n)
        assert fixed<=E and not any(u in S and v in S for u,v in E)
        for k in range(2,g):
            C=next(cycles_of(A,k),None)
            if C is not None:break
        else:break
        _,a,b=next(z for z in C if z[0]==0 and z[1:] not in fixed)
        i=red.index(a)
        if red[(i+1)%n]!=b:a,b=b,a;i=red.index(a)
        old=red[i:]+red[:i]
        forbidden={a,b};front={a,b}
        for _ in range(k-1):
            front={u for v in front for u,e in A[v]}-forbidden
            forbidden|=front
        j=next(j for j in range(2,n-1)
               if old[j] not in forbidden and old[j+1] not in forbidden and
                  edge(old[j],old[j+1]) not in fixed and
                  (a not in S or old[j] not in S) and
                  (b not in S or old[j+1] not in S))
        red=[old[0],*old[1:j+1][::-1],*old[j+1:]]
        N=ring(red)
        assert len(E-N)==len(N-E)==2 and fixed<=N
        changed={(0,*e) for e in N-E}
        AN=adj(N,blue,n)
        assert all(not any(changed.intersection(q) for q in cycles_of(AN,l)) for l in range(2,k+1))
        changes[k]+=1
    assert not E&blue
    for x in nverts:
        assert x in S or any(c==1 and v in S for v,(c,a,b) in A[x])
    for j in range(m):
        k=j*L
        for r in (0,1,2):
            assert any(a%3==b%3==r for a,b in fixed if k<=a<b<k+L)
    shortest=sum(1 for _ in cycles_of(A,g))
    print('order',n,'girth at least',g,'cycles of length g',shortest,
          'minimum',len(S),'switches',sorted(changes.items()))

if __name__=='__main__':
    verify_gap_counts()
    attain(4,6,7)
    attain(5,12,10)
    attain(6,12,22)
