from fractions import Fraction as Q
from random import Random
from itertools import product
rng=Random(3070)
pairs=[(i,j) for i in range(5) for j in range(i+1,5)]
runs=zeros=overlap=dirty=empty=0
for seed in range(100):
    N=[rng.randrange(2,5) for _ in range(5)]
    L=[range(z) for z in N]
    U=[[rng.randrange(-3,4) for v in V] for V in L]
    F={p:{(x,y):rng.randrange(-3,4) for x in L[p[0]] for y in L[p[1]] if rng.randrange(5)} for p in pairs}
    R={}; E={}
    marked=[(0,1),(2,3)] if seed%2==0 else [(0,1),(0,2)]
    for i,j in marked:
        p=i,j
        R[p]={k:0 for k in F[p]}
        seen=set()
        for _ in range(10):
            A=[x for x in L[i] if rng.randrange(2)]
            B=[y for y in L[j] if all((x,y) in F[p] for x in A) and rng.randrange(2)]
            alpha={x:rng.randrange(-3,4) for x in A}
            beta={y:rng.randrange(-3,4) for y in B}
            for x,y in product(A,B):
                overlap+=(x,y) in seen
                seen.add((x,y))
                R[p][x,y]+=alpha[x]*beta[y]
        zeros+=sum(R[p][k]!=0 and F[p][k]==0 for k in F[p])
        E[p]={k:F[p][k]-R[p][k] for k in F[p]}
        assert set(E[p])==set(F[p])==set(R[p])
    def ff(F,X,i,j): return F[i,j].get((X[i],X[j]),0)
    def literal(F,V):
        ans=0
        for X in product(*V):
            w=1
            for i in range(5): w*=U[i][X[i]]
            for i,j in pairs: w*=ff(F,X,i,j)
            ans+=w
        return ans
    total=0
    for bits in product([0,1],repeat=2):
        M=F.copy()
        for idx,p in enumerate(marked): M[p]=[E,R][bits[idx]][p]
        exact=literal(M,L)
        total+=exact
        if any(bits): continue
        T={(i,v):[(a,b) for a,b in M[0,1] if (a,v) in M[0,i] and (b,v) in M[1,i]] for i in [2,3,4] for v in L[i]}
        V=list(map(set,L)); peel=0
        jobs=[(i,v) for i in range(5) for v in L[i]]
        rng.shuffle(jobs)
        for i,v in jobs[:len(jobs)//2]:
            W=[sorted(A) for A in V]
            W[i]=[v]
            nei=[i]
            for j in range(5):
                if i!=j:
                    jj,ii=sorted((j,i))
                    W[j]=[x for x in W[j] if ((x,v) if j<i else (v,x)) in M[jj,ii]]
            ref=literal(M,W)
            if i>=2:
                C=[(a,b) for a,b in T[i,v] if a in V[0] and b in V[1]]
                assert set(C)=={(a,b) for a in W[0] for b in W[1] if (a,b) in M[0,1]}
                dirty+=len(C); empty+=not C
                z,t=[j for j in range(2,5) if j!=i]
                ans=0
                for (a,b),c,d in product(C,W[z],W[t]):
                    X=[a,b,0,0,0];X[i]=v;X[z]=c;X[t]=d
                    left=U[0][a]*U[1][b]*ff(M,X,0,1)
                    for j in range(2): left*=ff(M,X,j,i)
                    mid=U[z][c]*U[t][d]*U[i][v]*ff(M,X,z,t)
                    for j in [z,t]: mid*=ff(M,X,*sorted((j,i)))
                    right=1
                    for j in [0,1]:
                        for k in [z,t]: right*=ff(M,X,j,k)
                    ans+=left*mid*right
                assert ans==ref
            peel+=ref
            V[i].remove(v)
        assert peel+literal(M,V)==exact
        runs+=1
    assert total==literal(F,L)
assert Q(1)+Q(17,8)*(1-Q('.56'))==Q('1.935')
assert Q(1,4)+Q(11,8)*Q('.51')+Q(3,4)*Q('1.38')==Q('1.98625')
assert Q('.98')>Q('.49')*(1+Q('.98'))
assert Q(1,4)+Q(11,8)*Q(1,2)+Q(3,4)*Q(17,12)==2
assert runs and zeros and overlap and dirty and empty
print(f"{runs} signed cases, {overlap} overlapping cell occurrences, {zeros} numerical cancellations, {dirty} surviving dirty-triangle probes, {empty} empty local axes; exact rational PASS")
