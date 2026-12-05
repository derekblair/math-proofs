from fractions import Fraction as Q
from math import prod, comb
from random import Random
def interp(es, vals):
    co=[Q(0)]*len(es)
    for x,y in zip(es,vals):
        p=[Q(y,prod(x-z for z in es if z!=x))]
        for z in es:
            if z==x: continue
            a=[Q(0)]*(len(p)+1)
            for i,h in enumerate(p):a[i]-=z*h;a[i+1]+=h
            p=a
        for i,h in enumerate(p):co[i]+=h
    return co
def ev(c,x):return sum(z*x**j for j,z in enumerate(c))
rng=Random(77386); matrices=0; planted=0; qtops=[]
for p,q in [(3,4),(3,5),(4,5)]:
    ij=[(i,j) for i in range(3) for j in range(3)]
    es=[p*j-q*i for i,j in ij]
    assert len(set(es))==9
    qj=interp(es,[i for i,j in ij]);rj=interp(es,[comb(i,2) for i,j in ij])
    assert not qj[8] and qj[7]
    qtops.append(str(qj[7]))
    for a in range(160):
        C=[Q(rng.randrange(-11,12),rng.randrange(1,14)) for _ in ij]
        z=Q(rng.randrange(3,13),7); lam=Q(rng.randrange(3,13),7)
        eta=Q(rng.randrange(-3,4),197)
        weights=[(lam**i)*(z**e) for (i,j),e in zip(ij,es)]
        if a%2==0:
            C[0]=-sum(C[k]*weights[k]*(1+eta)**i for k,(i,j) in enumerate(ij) if k)
            planted+=1
        D=[sum(h*w*e**u for h,w,e in zip(C,weights,es)) for u in range(9)]
        actual=sum(h*w*(1+eta)**i for h,w,(i,j) in zip(C,weights,ij))
        assert actual==D[0]+eta*sum(a*b for a,b in zip(qj,D))+eta**2*sum(a*b for a,b in zip(rj,D))
        if a%2==0: assert actual==0
        matrices+=1
    os=[Q(1,prod(e-a for a in es if a!=e)) for e in es]
    assert all(sum(c*e**u for c,e in zip(os,es))==0 for u in range(8))
    assert sum(c*e**8 for c,e in zip(os,es))==1
    assert sum(c*i*e for c,(i,j),e in zip(os,ij,es))==qj[7]
print(dict(operatorChecks=matrices, planted=planted, q7=qtops))
