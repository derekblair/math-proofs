from itertools import product
from random import Random
from fractions import Fraction as Q

def exact(A,B):
    p,h,q=len(A),len(B),len(B[0])
    return [[next((k for k in range(h) if A[i][k] and B[k][j]),h)
             for j in range(q)] for i in range(p)]

def algo(A,B,d,u,b,T):
    p,h,q=len(A),len(B),len(B[0])
    L=[[i for i in range(p) if A[i][k]] for k in range(h)]
    R=[[j for j in range(q) if B[k][j]] for k in range(h)]
    Ans=[[h]*q for _ in A]; heavy=[]
    for k,(a,c) in enumerate(zip(L,R)):
        if min(len(a),len(c))<=d:
            T['light']+=1
            for i in a:
                for j in c: Ans[i][j]=min(Ans[i][j],k)
        else:
            heavy.append(k)
    if not heavy: T['noheavy']+=1
    assigned=set()
    def oracle(K,I,J):
        # Literal product, separate from the routine's sorted sparse scans.
        return {(i,j) for i in I for j in J if sum(A[i][k]*B[k][j] for k in K)>0}
    nodes=[]
    for s in range(0,len(heavy),b):
        K=heavy[s:s+b]
        P=oracle(K,range(p),range(q))-assigned
        if P:nodes.append((K,P))
        assigned|=P
    processed=set()
    while nodes:
        Y=[]; seenK=set(); costR=costC=0
        for K,P in nodes:
            assert seenK.isdisjoint(K)
            seenK.update(K)
            ar=[[k for k in K if A[i][k]] for i in range(p)]
            bc=[[k for k in K if B[k][j]] for j in range(q)]
            left=[]; keepR=set(); keepC=set()
            for i,j in P:
                assert any(A[i][k] and B[k][j] for k in K)
                if len(K)==1:
                    T['singleton']+=1; k=K[0]
                elif len(ar[i])<=u:
                    T['row']+=1; k=next(k for k in ar[i] if B[k][j])
                elif len(bc[j])<=u:
                    T['col']+=1; k=next(k for k in bc[j] if A[i][k])
                else:
                    T['branch']+=1
                    left.append((i,j));keepR.add(i);keepC.add(j);continue
                assert (i,j) not in processed
                processed.add((i,j)); Ans[i][j]=min(Ans[i][j],k)
            if left:
                I=K[:len(K)//2]; J=K[len(K)//2:]
                costR+=2*len(keepR);costC+=2*len(keepC)
                P1=oracle(I,keepR,keepC);P2=oracle(J,keepR,keepC)
                P1=set(left)&P1;P2=set(left)-P1 if set(left)-P1<=P2 else None
                assert P2 is not None
                if P1:Y.append((I,P1))
                if P2:Y.append((J,P2))
        assert costR*(u+1)<=2*sum(map(sum,A))
        assert costC*(u+1)<=2*sum(map(sum,B))
        nodes=Y
    assert assigned==processed
    return Ans

def test():
    T=dict.fromkeys(['light','noheavy','singleton','row','col','branch'],0)
    cases=0
    for vals in product(range(2),repeat=12):
        A=[vals[:3],vals[3:6]]
        B=[vals[6:8],vals[8:10],vals[10:]]
        d=(cases//3)%2
        u=1+(cases//2)%2
        b=2+(cases%3)
        assert algo(A,B,d,u,b,T)==exact(A,B)
        cases+=1
    rng=Random(623134)
    for a in range(1300):
        n=rng.randint(3,23)
        A=[[int(rng.random()<rng.choice((.1,.4,.6))) for _ in range(n)] for _ in range(n)]
        B=[[int(rng.random()<rng.choice((.1,.4,.6))) for _ in range(n)] for _ in range(n)]
        d=rng.randrange(0,n//3+1);u=rng.randrange(1,n//3+1);b=rng.randrange(2,n+1)
        assert algo(A,B,d,u,b,T)==exact(A,B)
        cases+=1
    assert all(T.values())
    print('literal correctness cases',cases,T)
test()

def W(a,g):
    if g<=a/2:return 2*a
    return a+g+a*a/(4*g)
N=100
for a0 in range(N+1):
    for g0 in range(N+1):
        a,g=Q(a0,N),Q(g0,N)
        assert W(a,g)<=a+W(1,g)-1
for x0 in range(100,169):
    x=Q(x0,100);g=x-1;w=W(1,g);delta=(x-3+w)/2
    d=2+delta-x; h=min(1,x-d)
    assert all(y<=2+delta for y in (2,x+d,2+delta,w+max(0,h-g),w-1+x-delta))
print('exact rational shape control',(N+1)**2,'parameter checks',69)
