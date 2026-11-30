"""Exact finite checks for periodic polynomial ambiguity."""
from collections import deque,Counter
from itertools import product
from random import Random

def eye(d):
    return tuple(tuple(int(i==j)for j in range(d))for i in range(d))
def mul(A,B,clip=2):
    values=(tuple(sum(x*y for x,y in zip(a,b))for b in zip(*B)) for a in A)
    return tuple(row if clip is None else tuple(min(clip,x)for x in row) for row in values)
def r_next(R,A):
    return frozenset(j for i in R for j,x in enumerate(A[i])if x)
def l_prev(L,A):
    return frozenset(i for i,row in enumerate(A)if any(row[j]for j in L))
def reachable(x,f):
    seen={x};todo=deque([x])
    while todo:
        for y in f(todo.popleft()):
            if y not in seen:seen.add(y);todo.append(y)
    return seen
def exact_count(R,A,L):
    return sum(A[i][j]for i in R for j in L)

def polynomial(A,U):
    # Requires idempotent Boolean support and stable R,L. No large SCC then.
    return all(A[i][i]<2 and not any(A[i][j] and A[j][i] for j in U-{i})for i in U)
def support(A):
    return tuple(tuple(int(x>0)for x in row)for row in A)
def test_stable(A,R,L):
    E=support(A);U=R&L
    return bool(U)and r_next(R,E)==R and l_prev(L,E)==L and mul(E,E,1)==E

def decide(mats,R,L):
    # Explicit monoid for the tiny replay only. PSPACE search stores one
    # clipped matrix and two vectors and guesses their words independently.
    Rs=reachable(R,lambda X:(r_next(X,A)for A in mats))
    Ls=reachable(L,lambda X:(l_prev(X,A)for A in mats))
    seen=set(mats);todo=deque(mats)
    while todo:
        A=todo.popleft()
        for X,Y in product(Rs,Ls):
            if test_stable(A,X,Y) and polynomial(A,X&Y):return A,X,Y
        for B in mats:
            C=mul(A,B)
            if C not in seen:seen.add(C);todo.append(C)
    return None

def growth_check(mats,witness):
    A,R,L=witness;k=len(A);B=eye(k)
    last=None
    for j in range(1,18):
        B=mul(B,A,None);z=exact_count(R,B,L)
        assert z>0
        last=z
    assert last is not None

def random_idempotent_replays():
    rng=Random(3906);stacks=contexts=0
    for d in range(1,7):
      for _ in range(120):
        A=tuple(tuple(rng.choice([0,0,0,1,1,2])for _ in range(d))for _ in range(d))
        A=mul(A,A);prev=None
        for k in range(1,11):
            E=support(A)
            if mul(E,E,1)==E:break
            A=mul(A,A)
        else:continue
        R=r_next(frozenset(i for i in range(d)if rng.randrange(2)),E)
        L=l_prev(frozenset(i for i in range(d)if rng.randrange(2)),E);U=R&L
        if not U:continue
        assert test_stable(A,R,L)
        contexts+=1
        if polynomial(A,U):
            growth_check(None,(A,R,L));continue
        for _ in range(8):
            m=rng.randint(2,10)
            B=eye(d)
            for _ in range(m):
                # Generate another weighting with the same support.
                C=tuple(tuple((rng.randint(1,4)if x else 0)for x in row)for row in A)
                if polynomial(C,U):
                    j=next(j for j in U if A[j][j]>=2)
                    C=tuple(tuple(2 if i==j==k else x for k,x in enumerate(row))
                        for i,row in enumerate(C))
                assert not polynomial(C,U)
                B=mul(B,C,None)
            assert exact_count(R,B,L)>=2**(max(0,m-1)//d)
            stacks+=1
    return contexts,stacks

def make_dfa_intersection(dr):
    """Weighted symbol alphabet (0,1,#), final # required; no epsilons."""
    d=1+sum(len(rows)+1 for rows,_ in dr)+2
    A=[[[0]*d for _ in range(d)]for _ in range(3)]
    F={2};s=3
    for a in (0,1,2):A[a][0][1+(a==2)]=1
    for a in (0,1):A[a][1][1]=1
    A[2][1][2]=A[2][2][2]=1
    for rows,final in dr:
      f=s+len(rows);F.add(f)
      for a in (0,1):A[a][0][s+rows[0][a]]=2
      if 0 not in final:A[2][0][f]=2
      for u,row in enumerate(rows):
        for a in (0,1):A[a][s+u][s+row[a]]=2
        if u not in final:A[2][s+u][f]=2
      A[2][f][f]=2
      s=f+1
    return tuple(tuple(tuple(row)for row in M)for M in A),frozenset(F)

def replay():
    rng=Random(189206);count=0;decision=0
    for _ in range(125):
        ds=[]
        for _ in range(rng.randrange(1,4)):
            k=rng.randint(1,5)
            ds.append((tuple(tuple(rng.randrange(k)for _ in range(2))for _ in range(k)),
                        frozenset(j for j in range(k)if rng.randrange(2))))
        Ms,F=make_dfa_intersection(ds)
        for h in range(5):
          for w in product(range(2),repeat=h):
            fail=0
            for rows,Z in ds:
                q=0
                for a in w:q=rows[q][a]
                fail+=q not in Z
            B=eye(len(Ms[0]))
            for a in w:B=mul(B,Ms[a],None)
            for k in range(1,4):
                B=mul(B,Ms[2],None)
                assert exact_count({0},B,F)==1+fail*(2**(h+k));count+=1
    for _ in range(250):
        d=rng.randrange(1,4)
        mats=tuple(tuple(tuple(rng.choice([0,0,1])for _ in range(d))for _ in range(d))
                        for _ in range(2))
        R=frozenset({0});L=frozenset(i for i in range(d)if rng.randrange(2))
        w=decide(mats,R,L)
        if w:growth_check(mats,w)
        decision+=1
    C,S=random_idempotent_replays()
    print(count,"exact reduction counts;",decision,"clipped-monoid decisions;",C,
          "stable idempotent contexts;",S,"branching-stack lower-bound checks")
if __name__=="__main__":replay()
