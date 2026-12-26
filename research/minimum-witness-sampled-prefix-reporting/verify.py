from itertools import product
from fractions import Fraction as F
from random import Random

def report(A,B,C,d,u,b,stats):
    P,N,Q=len(A),len(B),len(B[0])
    L=[[i for i in range(P) if A[i][k]] for k in range(N)]
    R=[[j for j in range(Q) if B[k][j]] for k in range(N)]
    O=set(); H=[]
    def emit(i,k,j):
        assert k<C[i][j] and (i,k,j) not in O
        O.add((i,k,j))
    for k in range(N):
        if min(len(L[k]),len(R[k]))<=d:
            for i in L[k]:
                for j in R[k]:
                    if k<C[i][j]:emit(i,k,j);stats['light']+=1
        else:H.append(k)
    def oracle(K,I,J):
        return {(i,j) for i in I for j in J if sum(A[i][k]*B[k][j] for k in K)}
    nodes=[]
    for start in range(0,len(H),b):
        K=H[start:start+b]
        W={(i,j) for i,j in oracle(K,range(P),range(Q)) if K[0]<C[i][j]}
        if W:nodes.append((K,W))
    final={(i,k,j) for i in range(P) for k in range(N) for j in range(Q)
           if A[i][k] and B[k][j] and k<C[i][j]}
    while nodes:
        seen_l=set();partials=set();complete_count=0; Y=[];mR=mC=0
        for K,W in nodes:
            assert seen_l.isdisjoint(K);seen_l.update(K)
            rows=[[k for k in K if A[i][k]] for i in range(P)]
            cols=[[k for k in K if B[k][j]] for j in range(Q)]
            more=set()
            for i,j in W:
                assert K[0]<C[i][j]
                if K[-1]>=C[i][j]:
                    assert (i,j) not in partials;partials.add((i,j));stats['partial']+=1
                else:
                    assert any((i,k,j) in final for k in K)
                    complete_count+=1
                if len(K)==1:
                    emit(i,K[0],j);stats['single']+=1
                elif len(rows[i])<=u:
                    for k in rows[i]:
                        if B[k][j] and k<C[i][j]:emit(i,k,j)
                    stats['row']+=1
                elif len(cols[j])<=u:
                    for k in cols[j]:
                        if A[i][k] and k<C[i][j]:emit(i,k,j)
                    stats['col']+=1
                else:
                    more.add((i,j));stats['branches']+=1
            if more:
                I={i for i,j in more}; J={j for i,j in more}
                mR+=len(I)*2;mC+=len(J)*2
                for X in (K[:len(K)//2],K[len(K)//2:]):
                    U={(i,j) for i,j in oracle(X,I,J)&more if X[0]<C[i][j]}
                    if U:Y.append((X,U))
        assert len(partials)<=P*Q and complete_count<=len(final)
        assert mR*(u+1)<=2*sum(map(sum,A))
        assert mC*(u+1)<=2*sum(map(sum,B))
        nodes=Y
    assert O==final
    return O

rng=Random(11733853)
kinds=['light','partial','single','row','col','branches']
S=dict.fromkeys(kinds,0)
for i,P,N,Q in [(i,2,3,2) for i in range(1000)]+[(i,rng.randrange(3,13),rng.randrange(4,17),rng.randrange(3,13)) for i in range(520)]:
    A=[[int(rng.random()<rng.choice((.23,.45,.75))) for x in range(N)] for i in range(P)]
    B=[[int(rng.random()<rng.choice((.23,.45,.75))) for j in range(Q)] for x in range(N)]
    sampled={k for k in range(N) if rng.random()<.3}
    C=[[min((k for k in sampled if A[i][k] and B[k][j]),default=N) for j in range(Q)] for i in range(P)]
    if i%2==0: C=[[rng.randrange(N+1) for j in range(Q)] for i in range(P)]
    O=report(A,B,C,rng.randrange(0,3),rng.randrange(1,4),rng.randrange(2,7),S)
    if i%2:
        for i1,j1 in product(range(P),range(Q)):
            assert min((k for i,k,j in O if i==i1 and j==j1),default=C[i1][j1])==min(
               (k for k in range(N) if A[i1][k] and B[k][j1]),default=N)
assert all(S.values());print('exact threshold reporter',1520,S)

for q in range(10):
    for p in (F(1,4),F(2,5),F(1,2)):
        prob=[F(0)]*(q+1)
        for sample in product((0,1),repeat=q):
            x=min((i for i,s in enumerate(sample) if s),default=q)
            wins=sum(sample)
            prob[x]+=p**wins*(1-p)**(q-wins)
        assert sum(prob)==1
        for t in range(q+1):assert sum(prob[t:])==(1-p)**t
        assert sum(i*f for i,f in enumerate(prob))==sum((1-p)**i for i in range(1,q+1))
print('finite weighted independent sample-tail checks',30)

n=32;h=5; labels=[(0,0)]*h+[(1,1)]*h+[(0,0)]*h+[(1,1)]*h+[(0,1),(1,0)]
A=[[int(i//(n//2)==u) for u,v in labels] for i in range(n)]
B=[[int(j//(n//2)==v) for j in range(n)] for u,v in labels]
K=range(2*h,4*h); sample={0,h,3*h}
C=[[min((k for k in sample if A[i][k] and B[k][j]),default=len(labels)) for j in range(n)] for i in range(n)]
assert all(any(A[i][k] and B[k][j] for k in range(len(labels))) for i,j in product(range(n),repeat=2))
W={(i,j) for i,j in product(range(n),repeat=2) if all(k<C[i][j] for k in K)}
assert len({i for i,j in W})==len({j for i,j in W})==n
unfiltered=sum(A[i][k]*B[k][j] for i,j,k in product(range(n),range(n),K))
assert unfiltered==2*h*(n//2)**2
assert sum(A[i][k]*B[k][j] for i,j in W for k in K)==0
assert not any(k in K for i,k,j in report(A,B,C,1,2,6,S))
print('nonzero-product projection stress',n,len(W),unfiltered,0)
assert F(3)*(F(9,4)-1)/(5-F(9,4))+F(4)*(3-F(9,4))/(5-F(9,4))==F(27,11)
assert F(2)*(3-F(9,4))/(5-F(9,4))==F(6,11)
print('dense listing comparison at s=0',F(27,11))
