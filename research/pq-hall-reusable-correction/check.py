"""Pure finite controls for a reusable two-syndrome Hall projection."""
from itertools import combinations
from math import prod
from random import Random

F=29
rng=Random(20261130)
def inv(x):
    return pow(x%F,-1,F)
def polynomial(a,x):
    return sum(c*pow(x,j,F) for j,c in enumerate(a))%F
def distance(A, D, t):
    groups={r:sum(y==r and c not in D for y,c in A) for r,c0 in A}
    sizes=sorted(s for s in groups.values() if s)
    return sum(sizes[:len(sizes)-t+1]) if len(sizes)>=t else 0
def transpose(A):
    return [(c,r) for r,c in A]
def isolation_test(A):
    return sum(sum(z==r for z,y in A)==1 and sum(z==c for y,z in A)==1 for r,c in A)==2

def proj(A, xs, yy):
    # A uses abstract indices; xs supplies distinct, nonzero row locators.
    coldegree={c:sum(c2==c for r2,c2 in A) for c in range(8)}
    rowdegree={r:sum(r2==r for r2,c2 in A) for r in range(8)}
    isolated=[(r,c) for r,c in A if rowdegree[r]==1]
    assert len(isolated)==2 and all(coldegree[c]==1 for r,c in isolated)
    alpha,beta=[xs[r] for r,c in isolated]
    z=dict(zip(isolated,(0,1)))
    k={}
    for d in range(8):
        if coldegree[d]==1:
            continue
        surv=[(r,c) for r,c in A if (r,d) in A and c!=d]
        assert len(surv)==2 and not any(i in z for i in surv)
        ax=[xs[r] for r,c in surv]
        for w in yy:
            if any((1+w*x)%F==0 for x in [alpha,beta]+ax):
                continue
            labels=[(1+w*beta)*(x-alpha)*inv(beta-alpha)*inv(1+w*x)%F for x in ax]
            if len(set(labels))==2 and not(set(labels)&set(z.values())):
                z.update(zip(surv,labels)); k[d]=w; break
        else:
            raise AssertionError("failed residue assignment")
    assert len(set(z.values()))==len(A)==14

    U=dict.fromkeys(A,0); key=0
    for d in range(8):
        rows={r:[(i,c) for i,c in A if r==i and c!=d] for r in range(8)}
        rows={r:g for r,g in rows.items() if g}
        xx=[xs[r] for r in rows]
        CC=-prod(-x for x in xx)%F
        v={x:inv(prod(x-y for y in xx if x!=y)) for x in xx}
        coeff=[rng.randrange(F) for _ in range(6)]
        key=(key+coeff[0])%F
        for r,group in rows.items():
            x=xs[r]
            if d in k:
                w=k[d]
                AA=CC*v[x]*(1+w*x)%F
                BB=CC*v[x]*(1+w*beta)*(x-alpha)*inv(beta-alpha)%F
            else:
                AA=CC*v[x]%F
                BB=AA*next(z[i] for i in isolated if i[1]!=d)%F
            if len(group)==1:
                i=group[0]
                assert BB==z[i]*AA%F
                local=[AA]
            else:
                i,j=group
                g=(BB-z[j]*AA)*inv(z[i]-z[j])%F
                local=[g,(AA-g)%F]
            value=polynomial(coeff,x)
            for i,g in zip(group,local):
                U[i]=(U[i]+g*value)%F

    def decode(msg):
        s0=sum(msg.values())%F
        s1=sum(z[i]*u for i,u in msg.items())%F
        if s0:
            match=[i for i in A if z[i]==s1*inv(s0)%F]
            assert len(match)==1
            msg=dict(msg); msg[match[0]]=(msg[match[0]]-s0)%F
        assert sum(msg.values())%F==sum(z[i]*u for i,u in msg.items())%F==0
        return sum(u*inv(xs[i[0]]) for i,u in msg.items())%F
    assert decode(U)==key
    for i in A:
        for delta in range(1,F):
            bad=dict(U); bad[i]=(bad[i]+delta)%F
            assert decode(bad)==key
    return 14*(F-1)

good_types=[
    [(r,r) for r in range(8)]+[(r,(r+1)%6) for r in range(6)],
    [(r,r) for r in range(8)]+[(r,r^1) for r in range(6)],
    [(r,r) for r in range(8)]+[(r,(r+1)%4) for r in range(4)]+[(4,5),(5,4)],
]
bad_types=[
    [(r,r) for r in range(7)]+[(r,(r+1)%7) for r in range(7)],
    [(r,r) for r in range(8)]+[(r,(r+1)%8) for r in range(6)],
]
count=0
for base in good_types:
    assert isolation_test(base)
    for _ in range(32):
        p=rng.sample(range(8),8); q=rng.sample(range(8),8)
        A=[(p[r],q[c]) for r,c in base]
        assert all(distance(S,(d,),6)>=3 for S in (A,transpose(A)) for d in range(8))
        assert distance(A,(),7)<=2
        for S in (A,transpose(A)):
            count+=proj(S,rng.sample(range(1,F),8),rng.sample(range(F),F))
for A in bad_types:
    assert not isolation_test(A)
    assert any(distance(S,(d,),6)<=2 for S in (A,transpose(A)) for d in range(8))
    assert distance(A,(),7)<=2
print(f'HALL-CORRECTION-CONTROLS-PASS orientations={3*32*2} nonzero_substitutions={count} core_cycle_types=3')

# Independent cheapest-group formulas by literal enumeration.
tests=0
for groups in range(9):
    for singles in range(groups+1):
        lengths=[1]*singles+[2]*(groups-singles)
        for t in range(1,8):
            erase=max(0,groups-t+1)
            optimum=min(sum(v) for v in combinations(lengths,erase))
            assert (optimum>=3)==(groups>=t+2 or groups==t+1 and singles<=1)
            tests+=1
print(f'GROUPED-DISTANCE-CONTROLS-PASS cases={tests}')
