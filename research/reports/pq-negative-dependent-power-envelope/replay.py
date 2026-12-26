from itertools import combinations,product,accumulate
from fractions import Fraction as F
from math import prod,lcm
from collections import deque
from random import Random

def admits(rows, law):
    sizes=tuple(map(len,rows))
    atoms=list(product(*(range(q) for q in sizes)))
    masses=[prod(rows[i][a] for i,a in enumerate(z)) for z in atoms]
    cells={}
    demand=[]
    for B,w in law.items():
        C=list(product(*(range(sizes[i]) for i in B)))
        for z in C:
            cells[B,z]=len(demand)
            demand.append(w/len(C))
    n=len(atoms)+len(demand)
    s,t=n,n+1
    unit=lcm(*(x.denominator for x in masses+demand))
    adj=[[] for _ in range(n+2)]
    def add(i,j,x):
        adj[i].append([j,int(x),len(adj[j])])
        adj[j].append([i,0,len(adj[i])-1])
    for i,z in enumerate(atoms):
        if masses[i]==0:continue
        add(s,i,unit*masses[i])
        for B in law:
            add(i,len(atoms)+cells[B,tuple(z[j] for j in B)],unit)
    for j,x in enumerate(demand):
        add(j+len(atoms),t,unit*x)
    flow=0
    while flow<unit:
        level=[-1]*(n+2)
        level[s]=0
        q=deque([s])
        while q and level[t]<0:
            i=q.popleft()
            for j,c,_ in adj[i]:
                if c>0 and level[j]<0: level[j]=level[i]+1;q.append(j)
        if level[t]<0:return False
        pos=[0]*(n+2)
        def send(i,x):
            if i==t:return x
            while pos[i]<len(adj[i]):
                e=adj[i][pos[i]]
                j,c,k=e
                if c and level[j]==level[i]+1:
                    y=send(j,min(x,c))
                    if y>0:
                        e[1]-=y;adj[j][k][1]+=y
                        return y
                pos[i]+=1
            return 0
        while flow<unit:
            x=send(s,unit-flow)
            if x==0:break
            flow+=x
    return True

def tilted(family,weights):
    mass={B:prod(weights[i] for i in B) for B in family}
    den=sum(mass.values())
    return {B:F(x,den) for B,x in mass.items()}

def cna(law,n,k):
    m=0
    for l in range(k):
        for X in combinations(range(n),l):
            x=set(X)
            sub={B:w for B,w in law.items() if x.issubset(B)}
            if not sub:continue
            t=sum(sub.values())
            for i,j in combinations(set(range(n))-x,2):
                a=sum(w for B,w in sub.items() if i in B)
                b=sum(w for B,w in sub.items() if j in B)
                c=sum(w for B,w in sub.items() if i in B and j in B)
                assert c*t<=a*b
                m+=1
    return m

def graphic_bases():
    E=list(combinations(range(4),2))
    out=[]
    for T in combinations(range(len(E)),3):
        reach={0}
        while True:
            nxt=reach|{v for i in T for u,v in (E[i],E[i][::-1]) if u in reach}
            if nxt==reach:break
            reach=nxt
        if len(reach)==4:out.append(T)
    return out

def eligible(p,alpha):
    q=len(p)
    return all(a**alpha.denominator<=F(m,q)**alpha.numerator
        for m,a in enumerate(accumulate(sorted(p,reverse=True)),1))

def main():
    rng=Random(512202)
    checked=count=nonuniform=0
    for n,k,bases in ((4,2,list(combinations(range(4),2))),
                      (5,3,list(combinations(range(5),3))),
                      (6,3,graphic_bases())):
        for _ in range(40):
            law=tilted(bases,[rng.randrange(1,7) for i in range(n)])
            count+=cna(law,n,k)
            a=[sum(w for B,w in law.items() if i in B) for i in range(n)]
            rows=[]
            for v in a:
                q=rng.randrange(2,5)
                rows0=[F(1,q)]*q
                d=F(1,2*q)
                while d>F(1,8192):
                    candidate=[F(1,q)+d]+[F(1,q)]*(q-2)+[F(1,q)-d]
                    if eligible(candidate,v):
                        rows0=candidate;break
                    d/=2
                nonuniform+=len(set(rows0))>1
                assert eligible(rows0,v)
                rows.append(rows0)
            assert admits(rows,law)
            checked+=1
    critical=[(F(7,10),F(3,10))]*4
    assert all(eligible(p,F(1,2)) for p in critical)
    assert not admits(critical,{(0,1):F(1,2),(2,3):F(1,2)})
    nonnec=[(F(3,5),F(1,5),F(1,5)),(F(1,2),F(8,25),F(9,50))]
    assert not any(eligible(p,F(1,2)) for p in nonnec)
    assert admits(nonnec,{(0,):F(1,2),(1,):F(1,2)})
    print(f'{checked} exact prescribed-law flow checks; {nonuniform} nonuniform inputs; {count} conditioned pair inequalities')
    print('Positive-correlation counterexample and strict finite sufficiency checked.')

if __name__=='__main__':main()
