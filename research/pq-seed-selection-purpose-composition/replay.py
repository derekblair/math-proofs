"""Exact classical controls plus synthetic noncommuting 2x2 arithmetic checks."""
from itertools import product
from fractions import Fraction as Q
import numpy as np

for k in range(1,5):
    for n in range(1,4):
        # seed projections all equiprobable; count only the restriction
        # to the uniform k-dimensional subspace, i.e. label zero is annihilator.
        labels=range(2**k)
        tuples=list(product(labels,repeat=n))
        val=Q(sum(0 in v for v in tuples),2*len(tuples))
        assert val==(1-(1-Q(1,2**k))**n)/2
        assert val**2<=Q(n,2**(k+1))
print("exact seed-list rank-one selection toy: 12 cases")

I=np.eye(2,dtype=complex)
pauli=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1.,-1.])]
sigma=I/2
sqi=np.sqrt(np.sqrt(2))
rng=np.random.default_rng(829)
loops=0
for case in range(64):
    rhos=[]
    for x in range(8):
        v=rng.normal(size=3)
        v*=.95*rng.random()/np.linalg.norm(v)
        rhos.append((I+sum(a*p for a,p in zip(v,pauli)))/16)
    env=sum(rhos)
    Bbound=max(2*max(np.linalg.eigvalsh(x)) for x in rhos) # 2^(-k)
    ds=[]
    for s in range(8):
        ds.append(sum(rhos[x] for x in range(8) if (x&s).bit_count()%2==0)-env/2)
    cg=[4*np.trace(d@d).real for d in ds] # two complementary output blocks
    assert np.mean(cg)<=Bbound+1e-13
    eps=0.
    for a,b in product(range(8),repeat=2):
        # Two-outcome noncommuting instrument, detecting nothing but E.
        v=rng.normal(size=3)
        v*=.9/np.linalg.norm(v)
        F=(I+sum(u*p for u,p in zip(v,pauli)))/2
        local=0.
        for d,Fj,c in ((ds[a],F,cg[a]),(ds[b],I-F,cg[b])):
            v,U=np.linalg.eigh(Fj)
            K=U@np.diag(v**.5)@U.conj().T
            Dj=K@d@K
            Sj=K@sigma@K
            v,U=np.linalg.eigh(Sj)
            P=U@np.diag(v**(-.25))@U.conj().T
            D=P@Dj@P
            assert 2*np.trace(D@D).real<=c+1e-12
            local+=sum(abs(np.linalg.eigvalsh(Dj)))
        assert local<=.5*np.sqrt(2*(cg[a]+cg[b]))+1e-12
        eps+=local/64
        loops+=1
    assert eps<=.5*np.sqrt(4*Bbound)+1e-12
print("synthetic noncommuting selection/weighted-defect controls:",loops)
