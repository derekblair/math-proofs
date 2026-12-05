from fractions import Fraction as F
from itertools import product
from random import Random
R=Random(59366)
def bad_starts(mask,d):
    return {i:next((j for j in range(i+1,len(mask)+1) if sum(mask[i:j])>(1-d)*(j-i)),None) for i in range(len(mask))}
def starts():
    c=0
    for n in range(10):
        for x in product((0,1),repeat=n):
            for d in (F(1,10),F(1,3),F(1,2),F(3,4)):
                B={i:j for i,j in bad_starts(x,d).items() if j is not None}
                cover=set()
                for i,j in B.items():
                    if i not in cover:
                        assert not cover.intersection(range(i,j))
                        cover.update(range(i,j))
                assert set(B)<=cover
                assert (1-d)*len(B)<=sum(x)
                c+=1
    return c
def fixture(h,d,pattern):
    b=(10*d.denominator+d.numerator-1)//d.numerator
    p=[0];q=[0]
    for j in range(2*b+2):
        a=R.randrange(1,h);p.append(p[-1]+a);q.append(q[-1]+h-a)
    A=[('a',i) for i in range(p[-1]+1)]; B=[('b',i) for i in range(q[-1]+1)]
    T=[list(zip(z,z[1:])) for z in (A,B)]
    E=T[0]+T[1]+[(A[i],B[j]) for i,j in zip(p,q)]
    claims={u:[] for u in A+B}; mid={}; G={}
    mark={}
    def add(x,y):
        G.setdefault(x,set()).add(y);G.setdefault(y,set()).add(x)
    for j,e in enumerate(E):
        x,y=e;z=('m',j);add(x,z);add(y,z);mid[frozenset(e)]=z
        claims[R.choice(e)].append(z)
    mate={}
    for u,Z in claims.items():
        R.shuffle(Z)
        if len(Z)%2:
            v=('addon',u);o=('outside high',u);add(u,v);add(v,o);Z.append(v)
        for x,y in zip(Z[::2],Z[1::2]):add(x,y);mate[x]=y;mate[y]=x
    for P in T:
        # For every prefix the marked count is >=δ length. The first schedule
        # is maximally delayed; the other puts a bank up front then spends it.
        cnt=0
        for j,e in enumerate(P,1):
            z=mid[frozenset(e)]
            ok=cnt<d*j or (pattern==1 and j<=len(P)//5)
            mark[z]=ok;cnt+=ok
            assert cnt>=d*j
    for j,(x,y) in enumerate(zip(p,q)):
        mark[mid[frozenset((A[x],B[y]))]] = j%3==1
    Q=1 << ((2*b*h+3).bit_length()); last=0; hit=False;n=0
    for j in range(b,2*b+3):
        C=A[:p[j]+1]+list(reversed(B[:q[j]+1]))
        P=[mid[frozenset((u,v))] for u,v in zip(C,C[1:]+C[:1])]
        k=[]; D={}
        for i,u in enumerate(C):
            x,y=P[i-1],P[i]
            if mate[x]==y and (mark[x] or mark[y]): k.append(i)
            else:
                for z in (x,y):
                    if z in claims[u] and mark[z]:
                        D[i,z]=mate[z]
        t=len(C);m=sum(mark[z] for z in P)
        assert t==j*h+2 and len(k)>=last-2 and len(D)>=max(0,m-2*len(k))
        assert len(set(D.values()))==len(D) and not (set(D.values()) & set(P))
        last=len(k)
        lo,hi=2*t-last,max(2*t,2*t+m-2*last)
        cand={lo,2*t,hi}
        if lo<=Q<=hi: cand.add(Q);hit=True
        for L in cand:
            ss=set(k[:max(0,2*t-L)]); DD=dict(list(D.items())[:max(0,L-2*t)])
            W=[]
            for i,u in enumerate(C):
                x,y=P[i-1],P[i];W.append(x)
                if i not in ss:
                    if (i,x) in DD: W.append(DD[i,x])
                    W.append(u)
                    if (i,y) in DD: W.append(DD[i,y])
            assert len(W)==len(set(W))==L and all(y in G[x] for x,y in zip(W,W[1:]+W[:1]))
            n+=1
    assert hit
    return n
print('Exhaustive binary path / rational density cases:',starts())
n=0;c=0
for h in (2,3,4,7,9,16,31,47):
    for d in (F(1,7),F(1,4),F(1,3),F(1,2),F(3,4),F(9,10)):
        for pattern in (0,1):
            c+=1;n+=fixture(h,d,pattern)
print(c,'literal nonuniform partially marked fixtures;',n,'actual simple cycles verified')
for b in range(11,101):
    for h in range(1,1001):
        Q=1<<((2*b*h+3).bit_length());j=(Q-4)//(2*h)
        assert b<=j<=2*b+2
        if Q!=2*j*h+4: assert b<=j<2*b+2 and (6*h+4)//2-h-2>=2*h
print('Bracket arithmetic: 90,000 integer parameter pairs')
