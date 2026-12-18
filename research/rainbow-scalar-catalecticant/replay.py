"""Exact K8 support, scalar-rank witnesses, GF(8^2) lift, and local counting controls."""
from itertools import product, combinations
from collections import Counter
from random import Random
from math import prod

def circular(q, root=0):
    a=list(range(q)); R=[]
    for _ in range(q-1):
        R.append([(a[i],a[-1-i]) for i in range(q//2) if root not in (a[i],a[-1-i])])
        a=[a[0],a[-1]]+a[1:-1]
    return R

def full_circular(q):
    return circular(q,None)

def supports(R):
    sup={}
    for E in product(*R):
        c=Counter(u for e in E for u in e)
        sup.setdefault(tuple(c[u] for u in range(1,len(R)+1)),E)
    return sup

def recursive_count(R):
    n=len(R);target=(2,)*n
    D={(0,)*n:1}
    for C in R:
        Q=Counter()
        for a,k in D.items():
            for x,y in C:
                if a[x-1]==2 or a[y-1]==2:continue
                u=list(a);u[x-1]+=1;u[y-1]+=1
                Q[tuple(u)]+=k
        D=Q
    return D.get(target,0)

def brute_count(R):
    return sum(Counter(z for e in W for z in e)=={u:2 for u in range(1,len(R)+1)} for W in product(*R))

def choose_cis(P,R,S):
    for u,v in product(P,repeat=2):
        key=tuple(2+x-y for x,y in zip(u,v))
        W=S[key]
        assert all(e in C for e,C in zip(W,R)) and len(set(map(frozenset,W)))==len(W)
        assert tuple(sum(i in e for e in W) for i in range(1,8))==key
        assert (key==(2,)*7)==(u==v)

# Immutable explicit clique. The replay does not rerun or trust the heuristic that discovered it.
P=[tuple(map(int,s)) for s in '''
1110121 1012111 2111101 1211110 1020211 2021110 0121111
1111012 1110202 2111020 1102021 0202111 1101211 0211102
1021021 0211021 1122010 0101122 0112120 1212001 1102102
2120011 2010112 1021102 2110210 0011212 0112201 1011220
2102110 0210211 1220101 2001121 1121200 2201011 1200112
'''.split()]
assert len(P)==len(set(P))==35 and all(sum(u)==7 for u in P)
R=circular(8);S=supports(R)
assert prod(map(len,R))==2187 and len(S)==1079
# An independent positional packed convolution inventories the exact same support.
codes={0}
for C in R:
    E=[(1<<(3*(u-1)))|(1<<(3*(v-1))) for u,v in C]
    codes={p+e for p in codes for e in E}
decode=lambda a:tuple((a>>(3*j))&7 for j in range(7))
assert {decode(c) for c in codes}==set(S)
choose_cis(P,R,S)
print('local exact',prod(map(len,R)),len(S),len(P),'all-support ordered pairs',len(P)**2)

def mul(x,y):
    # x^6+x+1, and standard polynomial-basis binary labels.
    z=0
    while y:
        if y&1:z^=x
        y>>=1;x<<=1
        if x&64:x^=0x43
    return z

def powers(b,L):
    A=[1]
    for _ in range(L):A.append(mul(A[-1],b))
    return A

def lift():
    g=64; q=8
    primitive=powers(2,63)
    assert len(set(primitive[:-1]))==63 and primitive[-1]==1
    sub=sorted({0,*primitive[::9]})
    assert len(sub)==q and all(a^b in sub and mul(a,b) in sub for a,b in product(sub,repeat=2))
    assert 2 not in sub
    flat=lambda a,x:(x,mul(1^mul(2,x),a))
    flats=[[flat(a,x) for x in sub] for a in range(g)]
    V=set(sum(flats,[])); assert len(V)==g*q
    original=lambda a,b:(a[0]^b[0],a[1]^b[1])
    patch={}
    used=set()
    for a,F in enumerate(flats):
        palette={(y,mul(mul(2,y),a)) for y in sub if y!=0}
        assert len(palette)==q-1 and not (palette&used)
        assert {original(u,v) for u,v in combinations(F,2)}==palette
        used|=palette
        for color,matching in zip(sorted(palette),full_circular(q)):
            for u,v in matching:
                patch[frozenset((F[u],F[v]))]=color
    groups={}
    for u,v in combinations(sorted(V),2):
        c=patch.get(frozenset((u,v)),original(u,v))
        U=groups.setdefault(c,set())
        assert u not in U and v not in U
        U.update((u,v))
    assert len(groups)==len(V)-1 and all(U==V for U in groups.values())
    anchors=[(0,a) for a in primitive[:-1]]
    C=list(zip(anchors,anchors[1:]+anchors[:1]))
    assert len({frozenset(e) for e in C})==len(C)==g-1
    assert Counter(z for e in C for z in e)=={u:2 for u in anchors}
    assert {original(u,v) for u,v in C}==set(groups)-used
    print('lift actual',len(V),len(groups),'proper matchings;',len(C),'rainbow anchor-cycle edges')
    return flats,C,V

F,C,V=lift()
rng=Random(771903)
for _ in range(128):
    allowed=[[e for e in A if rng.randrange(2)] for A in R]
    assert recursive_count(allowed)==brute_count(allowed)
b=recursive_count(R)
assert b==brute_count(R) and b>0
print('graph-aware independent local controls',128,'all-allowed local count',b)
# Actual singleton restrictions on all 512 vertices. Recount incidences from the
# assembled edge graph; check diagonal and multiple off-diagonal gadgets.
for off in [(),(0,),(27,),(0,1,2),(15,63)]:
    actual=list(C)
    for j,f in enumerate(F):
        u=P[(13*j+1)%35];v=u if j not in off else P[(13*j+2)%35]
        E=S[tuple(2+x-y for x,y in zip(u,v))]
        actual.extend((f[a],f[b]) for a,b in E)
    di=Counter(y for e in actual for y in e)
    assert len(actual)==511 and (len(di)==511 and all(k==2 for k in di.values()))==(not off)
print('lifted prescribed identity entries',5)

# A 3-variable, 8-query zero-transcript adversary for the 9-node normalized
# ternary rule. F7 uses cube root w=2; degree is 6 and x is normalized at 1.
prime=7;nodes=(1,2,4); a=b=4
Fpoly={(6-i-j,i,j):pow(a,-i,prime)*pow(b,-j,prime)%prime
       for i,j in product(range(3),repeat=2)}
def f(y,z):return sum(c*y**i*z**j for (_,i,j),c in Fpoly.items())%prime
assert Fpoly[2,2,2]!=0
assert [((y,z),f(y,z)) for y,z in product(nodes,repeat=2) if f(y,z)]==[((a,b),2)]
print('explicit 8-node adversary',Fpoly[2,2,2],f(a,b))
