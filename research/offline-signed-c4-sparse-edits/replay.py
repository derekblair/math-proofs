from collections import Counter
from fractions import Fraction as F
from itertools import combinations,permutations
from random import Random

def mul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]

def edge(u,v):
    return (u,v) if u<v else (v,u)

def solve(n,old,events,s):
    Q=sorted({edge(u,v) for u,v,_ in events});idx={e:i for i,e in enumerate(Q)}
    if not Q:return [],Counter()
    A=[[0]*n for _ in range(n)];N=[[] for _ in range(n)]
    for u,v in Q:N[u].append(v);N[v].append(u)
    for (u,v),a in old.items():
        if (u,v) not in idx:A[u][v]=A[v][u]=a
    A2=mul(A,A); A3=mul(A2,A)
    W=[[0]*len(Q) for _ in Q]
    a0=[A3[u][v] for u,v in Q]
    for i,(u,v) in enumerate(Q):
        for j in range(i):
            x,y=Q[j]
            if len({u,v,x,y})==3:
                _,=set((u,v))&set((x,y))
                a,b=set((u,v))^set((x,y))
                w=A2[a][b]
            else:
                w=A[u][x]*A[v][y]+A[u][y]*A[v][x]
            W[i][j]=W[j][i]=w
    X=[old.get(e,0) for e in Q]; now=X[:];snap=[]
    for i,(u,v,d) in enumerate(events):
        if i%s==0:snap.append(now[:])
        now[idx[edge(u,v)]]+=d
    B=mul(snap,W)
    hist=Counter();out=[]
    def weight(a,b):
        j=idx.get(edge(a,b))
        return A[a][b] if j is None else X[j]
    for i,(u,v,d) in enumerate(events):
        k=idx[edge(u,v)];mu=B[i//s][k]
        for a,b,delta in events[i-i%s:i]:
            mu+=delta*W[k][idx[edge(a,b)]]
        r=0; seen=set()
        def add(a,b,case):
            nonlocal r
            if len({u,v,a,b})<4:return
            assert (a,b) not in seen
            seen.add((a,b));hist[case]+=1
            r+=weight(u,a)*weight(a,b)*weight(b,v)
        for a in N[u]:
            for b in N[a]:add(a,b,'first-middle')
        for a in N[u]:
            for b in N[v]:
                if edge(a,b) not in idx:add(a,b,'first-last')
        for b in N[v]:
            for a in N[b]:
                if edge(u,a) not in idx:add(a,b,'middle-last')
        total=a0[k]+mu+r
        direct=sum(weight(u,a)*weight(a,b)*weight(b,v) for a,b in permutations(range(n),2) if len({u,v,a,b})==4)
        assert total==direct
        out.append(d*total);X[k]+=d
    return out,hist

def literal(n,old,events):
    A=dict(old)
    cycles=[]
    for u,v,w,x in combinations(range(n),4):
        for a,b,c in [(v,w,x),(v,x,w),(w,v,x)]:
            cycles.append([edge(u,a),edge(a,b),edge(b,c),edge(c,u)])
    def total():
        z=0
        for a,b,c,d in cycles:z+=A.get(a,0)*A.get(b,0)*A.get(c,0)*A.get(d,0)
        return z
    out=[];start=total()
    for u,v,d in events:
        e=edge(u,v);A[e]=A.get(e,0)+d;after=total();out.append(after-start);start=after
    return out

def tests():
    rng=Random(88763);terms=Counter()
    for i in range(220):
        n=rng.randrange(2,10);pairs=list(combinations(range(n),2))
        A={e:F(rng.randrange(-4,5),rng.randrange(1,6)) for e in pairs if rng.randrange(8)}
        Q=[e for e in pairs if rng.randrange(3)==0] or pairs[:1]
        E=[(*rng.choice(Q),F(rng.randrange(-4,5),rng.randrange(1,6)))
           for _ in range(rng.randrange(0,42))]
        if len(E)>=3:
            u,v,d=E[0]; E[1]=(v,u,-d);E[2]=(u,v,0)
        ans,k=solve(n,A,E,1+i%11);terms.update(k)
        assert ans==literal(n,A,E)
    assert all(terms[k] for k in ('first-middle','first-last','middle-last'))
    n=14; A={e:F(3*e[0]-e[1],7) for e in combinations(range(n),2)}
    Q=[(i,i+1) for i in range(0,n-1,2)]
    E=[(*rng.choice(Q),F(rng.randrange(-3,4),rng.randrange(1,7))) for _ in range(90)]
    answer,remainder=solve(n,A,E,7)
    assert answer==literal(n,A,E) and not remainder
    print('PASS 220 exact signed streams, dense-old matching control, all three degree-square residual cases')
if __name__=='__main__':tests()
