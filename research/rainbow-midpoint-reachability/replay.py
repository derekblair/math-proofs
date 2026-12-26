from itertools import product
from random import Random

def factorization(n):
    row=list(range(n))
    for _ in range(n-1):
        yield [tuple(sorted((row[i],row[n-1-i]))) for i in range(n//2)]
        row=[row[0],row[-1],*row[1:-1]]

COLORS=(0,1,2,5,6,8,9,11)
def degrees(matches,root=None):
    S={0};counts=[]
    for match in matches:
        W=[(1<<(2*u))|(1<<(2*v)) for u,v in match if root not in (u,v)]
        T=set()
        for w in W:T.update(s+w for s in S if not s&(w<<1))
        S=T;counts.append(len(S))
    return counts,S

def gf16(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1;y>>=1
        if x&16:x^=19 # X^4+X+1
    return z

def small_lift():
    sub=[x for x in range(16) if gf16(gf16(x,x),gf16(x,x))==x]
    assert len(sub)==4
    c=next(x for x in range(16) if x not in sub)
    V=list(product(sub,range(16)));N=len(V)
    G=[[(x,gf16(1^gf16(c,x),a)) for x in sub] for a in range(16)]
    assert {v for group in G for v in group}==set(V)
    owner={v:a for a,group in enumerate(G) for v in group}
    assert len(owner)==N
    pal=[[(x,gf16(gf16(c,x),a)) for x in sub if x] for a in range(16)]
    assert len({d for L in pal for d in L})==3*len(G)
    seen={}
    for u in V:
        for v in V:
            if u<v:
                d=(u[0]^v[0],u[1]^v[1])
                seen[u,v]=d
    for group,colors in zip(G,pal):
        for match,col in zip(factorization(4),colors):
            for i,j in match:seen[tuple(sorted((group[i],group[j])))]=col
    by={}
    for (u,v),d in seen.items():
        S=by.setdefault(d,set())
        assert u not in S and v not in S
        S.update((u,v))
    assert len(by)==N-1 and all(len(S)==N for S in by.values())
    assert all(seen[tuple(sorted((u,v)))] in pal[owner[u]]
               for u in V for v in V if u<v and owner[u]==owner[v])
    print('finite field lift:',N,'vertices and',N-1,'perfect matching colors')

def determinant(A,p):
    M=[r[:] for r in A];z=1
    for j in range(len(A)):
        i=next((i for i in range(j,len(A)) if M[i][j]),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];z=-z
        a=M[j][j];z=z*a%p
        inv=pow(a,-1,p)
        for i in range(j+1,len(A)):
            b=M[i][j]*inv%p
            if b:
                for c in range(j+1,len(A)):M[i][c]=(M[i][c]-b*M[j][c])%p
    return z%p

def sieve(n,opts,p,X):
    A=[[0]*n for _ in range(n)];value=0
    for bit in range(1<<n):
        for c,es in enumerate(opts):
            for u,v in es:
                A[u][v]=X[u,v] if bit>>c&1 else 0
                A[v][u]=X[v,u] if bit>>c&1 else 0
        value+=((-1)**(n-bit.bit_count()))*determinant(A,p)
    return value%p

def sieve_check():
    rng=Random(43177);p=65521
    verdicts=set()
    for n in (3,5,7):
        old=list(factorization(n+1))
        for _ in range(16):
            opts=[[e for e in L if n not in e and rng.randrange(6)<5] for L in old]
            truth=False
            for select in product(*opts):
                count=[0]*n
                for u,v in select:count[u]+=1;count[v]+=1
                if all(d==2 for d in count):truth=True;break
            verdicts.add(truth)
            values=[]
            for _ in range(3):
                X={(u,v):rng.randrange(p) for es in opts for a,b in es for u,v in [(a,b),(b,a)]}
                values.append(sieve(n,opts,p,X))
            assert any(values)==truth
    assert verdicts=={False,True}
    print('one-sided sieve replay:',48,'circular-factorization subinstances')

if __name__=='__main__':
    P=list(factorization(16)); matches=[P[c] for c in COLORS]
    counts,S=degrees(matches)
    root_counts,T=degrees(matches,0)
    assert counts==[8,64,491,3485,21514,110505,425609,1145639]
    assert len(T)==sum(1 for s in S if s&3==0) and T<=S and T
    print('gadget:',*counts,'root-zero',len(T))
    small_lift();sieve_check()
