#!/usr/bin/env python3
from itertools import product
from random import Random
from collections import Counter

K=6
labels=range(K)
even={z for z in range(1<<K) if z.bit_count()%2==0}
odd=set(range(1<<K))-even
full=set(product(even,odd))

def P(n):
    if n==0:yield ()
    else:
        for p in P(n-1):
            for j in range(max(p,default=-1)+2):yield p+(j,)

part=list(P(K))
assert len(set(part))==len(part)==203
groups=[[sum(1<<i for i in labels if p[i]==j) for j in range(max(p)+1)] for p in part]

def rank_partition(supports):
    return min(K-len(part)+sum(sum(bool(a&g) for g in part)>=2 for a in supports) for part in groups)

def A(p,v): return v,p
def B(p,v): return v,p^v
def tau(p,v):return p,p^v
def xor(x,y):return x[0]^y[0],x[1]^y[1]

def fork(X,Y):
    if len(X)==len(full):return full
    W={xor(A(*x),B(*y)) for x,y in product(X,Y)}
    return W|{tau(*w) for w in W}
def literal_tree(T):
    if isinstance(T,int):return {(0,1<<T)}
    return fork(literal_tree(T[0]),literal_tree(T[1]))
def support(T):
    return 1<<T if isinstance(T,int) else support(T[0])|support(T[1])
def span(a):
    S={0}
    for p in a:
        if p not in S:S|={s^p for s in S}
    return frozenset(S)
def diff(U):
    return {x^y for x,y in product(U,U)}

def select(F):
    # An independent actual vector picked from each used factor. States
    # with the same span only differ by the witness, so keep one witness.
    states={frozenset({0}):()}
    for i,S in enumerate(F):
        new=dict(states)
        for V,w in states.items():
            for d in S-V:
                W=V|{q^d for q in V}
                new.setdefault(W,w+((i,d),))
        states=new
    W=max(states,key=len)
    return W,states[W]

rng=Random(30114795)
def T(x):
    if len(x)==1:return x[0]
    j=rng.randrange(1,len(x))
    return T(x[:j]),T(x[j:])

samples={}
scalar_checks=0;high_hull_checks=0
for m in range(1,64):
    use=[i for i in labels if m>>i&1]
    data=[]
    for j in range(4):
        x=use+rng.choices(use,k=j)
        rng.shuffle(x)
        literal=T(x)
        U=literal_tree(literal)
        L={v for p,v in U}
        D=diff(L)
        assert span(D)=={a for a in even if (a&~m)==0}
        H={p for p,v in U}
        if isinstance(literal,int):assert span(diff(H))=={0}
        else:
            u,w=map(support,literal)
            assert span(diff(H))==span({a for a in even if a&~u==0 or a&~w==0})
            high_hull_checks+=1
        for a in range(1,64):
            if (a&~m)!=0 or a==m:continue
            raw={(2*((p&a).bit_count()%2)+(v&a).bit_count()%2) for p,v in U}
            assert {2,3}<=raw
            split=not isinstance(literal,int) and {support(literal[0]),support(literal[1])}=={a,m^a}
            assert (raw=={2,3})==split
            scalar_checks+=1
        data.append((U,L,D))
    samples[m]=data

literal_count=Counter()
families=[]
for n in range(10):
    for i in range(27):
        supports=[rng.randrange(1,64) for _ in range(n)]
        literal=[rng.choice(samples[s]) for s in supports]
        families.append((supports,literal))
for n in (1,4,5):
    families.append(([63]*n,[samples[63][i%4] for i in range(n)]))
actual_products=0;corank_checks=0
for supports,S in families:
    all_d=[d for w,v,d in S]
    r=rank_partition(supports)
    W,w=select(all_d)
    assert len(W)==1<<r and len(w)==r
    assert len({i for i,d in w})==r
    assert all(d in all_d[i] for i,d in w)
    literal_count[r]+=1
    if r==4:
        assert any(W=={v for v in even if (v&m).bit_count()%2==0}
                   for m in range(1,63))
        corank_checks+=1
    if r==5 and actual_products<40:
        hh=(actual_products%2==0)
        X={(p,1) for p in even} if hh else {(0,v) for v in odd}
        X|={tau(*w) for w in X}
        for Y,L,D in S:X=fork(X,Y)
        assert X==full
        actual_products+=1
assert rank_partition([63])==1 and rank_partition([63]*4)==4 and rank_partition([63]*5)==5
print("six-mark rooted projection span controls",sum(map(len,samples.values())), "high hulls",high_hull_checks,"compressed scalar projections",scalar_checks)
print("partition formula vs exact independent actual witnesses",len(families),dict(sorted(literal_count.items())))
print("complete physical products",actual_products,"and corank-one parity-span checks",corank_checks)
print("one full support arm is connected but certifies rank one")
