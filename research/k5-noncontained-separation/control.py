from fractions import Fraction as Q
from random import Random
from itertools import product
from collections import defaultdict
rng=Random(19497)
nine=[(i,j) for i in range(5) for j in range(i+1,5) if (i,j)!=(0,1)]
tests=zo=lo=hi=distinct=0
for case in range(150):
    V=[list(range(rng.randrange(2,6))) for _ in range(5)]
    U=[[rng.randrange(-3,4) for v in L] for L in V]
    E={(i,j):{(x,y):rng.randrange(-3,4) for x,y in product(V[i],V[j]) if rng.randrange(4)} for i,j in nine}
    # A noncontained implicit AB factor, with length 1..4 separation.
    R=1+case%4
    A=[[rng.randrange(-3,4) for a in V[0]] for _ in range(R)]
    B=[[rng.randrange(-3,4) for b in V[1]] for _ in range(R)]
    def val(i,j,x,y):return E[i,j].get((x,y),0)
    def f(i,j,X):return val(i,j,X[i],X[j])
    def wt(X):
        w=1
        for i,j in nine:w*=f(i,j,X)
        for i in range(5):w*=U[i][X[i]]
        return w
    literal=sum(wt(X)*sum(A[t][X[0]]*B[t][X[1]] for t in range(R)) for X in product(*V))
    for apexLimit,keyLimit in [(0,0),(2,3),(5,4),(30,30)]:
        L=list(map(set,V)); jobs=[]
        while True:
            ready=[(i,v) for i in range(5) for v in L[i] if sum(
                (v,y) in E[i,j] for j in range(i+1,5) if (i,j) in E for y in L[j])+
                sum((x,v) in E[j,i] for j in range(i) if (j,i) in E for x in L[j])
                <=(apexLimit if i<2 else keyLimit)]
            if not ready:break
            i,v=rng.choice(ready);jobs.append((i,v));L[i].remove(v)
        total=0
        for t in range(R):
            tab=[]
            for twin in range(2):
                K=[twin,2,3,4]; D=defaultdict(int); S=list(map(set,V))
                coeff=[A,B][twin][t]
                for i,v in jobs:
                    if i in K:
                        P=[S[j] if j!=i else [v] for j in K]
                        accum=defaultdict(int)
                        if i==twin:
                            for a,c,d,e in product(*P):
                                if not all((a,z) in E[twin,j] for j,z in zip([2,3,4],[c,d,e])):continue
                                w=coeff[a]*U[twin][a]*val(twin,2,a,c)*val(twin,3,a,d)*val(twin,4,a,e)
                                if w==0:zo+=1
                                accum[c,d,e]+=w
                        else:
                            x,y=[j for j in K if j>=2 and j!=i]
                            Sx=[a for a in S[twin] if (a,v) in E[twin,i]]
                            for a,b in product(S[x],S[y]):
                                q={i:v,x:a,y:b}
                                accum[q[2],q[3],q[4]]=sum(coeff[u]*U[twin][u]*val(twin,i,u,v)*val(twin,x,u,a)*val(twin,y,u,b) for u in Sx)
                        for (c,d,e),w in accum.items():
                            if all(key in E[role] for key,role in [((c,d),(2,3)),((c,e),(2,4)),((d,e),(3,4))]):
                                D[c,d,e]+=w;lo+=1
                    S[i].remove(v)
                for c,d in E[2,3]:
                    if c not in L[2] or d not in L[3]:continue
                    for e in L[4]:
                        if (c,e) not in E[2,4] or (d,e) not in E[3,4]:continue
                        D[c,d,e]+=sum(coeff[u]*U[twin][u]*val(twin,2,u,c)*val(twin,3,u,d)*val(twin,4,u,e) for u in L[twin]);hi+=1
                tab.append(D)
            for (c,d,e),x in tab[0].items():
                total+=x*tab[1].get((c,d,e),0)*U[2][c]*U[3][d]*U[4][e]*val(2,3,c,d)*val(2,4,c,e)*val(3,4,d,e)
        assert total==literal
        tests+=1
a,b,h=Q('.6637'),Q('.4619'),Q('1.674')
assert 1+2*(1-a)<h and 1+Q(5,4)*(1-b)<h
assert a<b*(1+a)
assert (a+b+a*b)**2<4*a*b*h
assert lo and hi and zo
print(tests,'signed exact comparisons;',lo,'peeled entries;',hi,'dense entries;',zo,'live zero apex contributions; exact 1.674 PASS')
