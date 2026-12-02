from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import floor

def graph(n, E):
    g=[set() for _ in range(n)]
    for i,j in E:
        assert i!=j and j not in g[i]
        g[i].add(j); g[j].add(i)
    return g

def paths(g,u,v):
    def walk(i,seen,d):
        if i==v:out.add(d);return
        for j in g[i]-seen:walk(j,seen|{j},d+1)
    out=set();walk(u,{u},0);return out

def cycles(g):
    ans=set()
    for t in range(len(g)):
        def go(u,used,size):
            if size>=3 and t in g[u]:ans.add(size)
            for w in g[u]-used:
                if w>t:go(w,used|{w},size+1)
        go(t,{t},1)
    return ans

def models():
    cube=[(i,j) for i in range(8) for j in range(i+1,8) if (i^j).bit_count()==1 and (i,j)!=(0,1)]
    prism=[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(1,4),(2,5)]
    return [(8,cube,(0,1)),(6,prism,(0,3))]

def ring(S, kinds):
    made=[]; turns=[]; M=0
    for n,E,(u,v) in S:
        made.extend((x+M,y+M) for x,y in E)
        turns.append((u+M,v+M));M+=n
    I=list(range(M+1)); added=0
    for h,k in enumerate(kinds):
        v=turns[h][1];u=turns[(h+1)%len(S)][0]
        if k==0:I[u]=v
        if k==1:made.append((u,v))
        if k==2:made.extend([(u,M),(M,v)]);added+=1
    assert added<=1
    names={x:i for i,x in enumerate(sorted(set(I[:M+added])))}
    G=graph(len(names),[(names[I[u]],names[I[v]]) for u,v in made])
    assert len(G)==sum(x[0] for x in S)-kinds.count(0)+kinds.count(2)
    assert sorted(len(x) for x in G).count(2)==added and min(map(len,G))==3-added
    return G

a,b=models()
base={i: (paths(graph(S[0],S[1]),*S[2]),cycles(graph(S[0],S[1]))) for i,S in enumerate((a,b))}
for P,C in base.values():assert min(P)>=3 and max(C)>3
N=0
for choices in ((0,1),(0,0),(0,1,0),(1,0,1),(0,1,0,1)):
    S=[(a,b)[i] for i in choices]
    k=len(S)
    for kinds in list(product((0,1),repeat=k))+[(2,)+(1,)*(k-1)]:
        G=ring(S,kinds)
        Y=set.union(*(base[i][1] for i in choices))
        Y|={sum(z)+sum(kinds) for z in product(*(base[i][0] for i in choices))}
        assert cycles(G)==Y,(choices,kinds,cycles(G),Y)
        N+=1
print('Exact literal mixed/self ring spectra:',N,'controls')

def phase(K):
    ring=sorted({Fraction(k,1<<(k.bit_length()-1)) for k in range(1,K+1)}|{Fraction(2)})
    return Fraction(2)/max(q/p for p,q in zip(ring,ring[1:]))
assert [phase(k) for k in (2,3,4,5,7,16,31)]==[Fraction(1),Fraction(4,3),Fraction(4,3),Fraction(3,2),Fraction(8,5),Fraction(16,9),Fraction(32,17)]
print('Phase bounds exact')

def r3(S):
    return [t for t in combinations_with_replacement(S,3) if (sum(t)+3)%8==0]
assert r3((0,4,6,7))==[(0,6,7),(7,7,7)]
assert r3((1,4,6,7))==[(1,6,6),(7,7,7)]
print('Three-copy terminal-cardinality residue tables exact')
K=0
for A in range(2,128):
    for B in range(A,2*A):
        e=4
        while e*(2*A-B)<=A*B:e*=2
        k=e//A+1
        assert k>=2 and e<k*A<=k*B<2*e
        assert k<=(2*B)//(2*A-B)+1
        K+=1
print('Explicit narrow-ring sizes:',K,'integer interval controls')
def d(x):return x>=4 and x&(x-1)==0
powers=[1<<e for e in range(3,11)]
def good(S):
    return (len(S)==4 and min(S)>=3 and all(not d(x+j) for j in (3,5,6,8) for x in S)
            and all(any(d(x+y+j) for x,y in product(S,repeat=2)) for j in (1,3))
            and all(any(d(x+y+z+j) for x,y,z in product(S,repeat=3)) for j in (0,3)))
N=0
for e,f,h in product(powers,repeat=3):
    for c in (h-f,h-e+1):
        assert not good({4,e-2,f-1,c})
        N+=1
for e,f,h,k in product(powers,repeat=4):
    if k==8:continue
    assert not good({e,f-1,h-2,k-4})
    N+=1
print('Modular four-length derivation finite independent sample:',N)
