"""Exact finite controls for the written channel proof, no real cryptography."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product, combinations

# For qubit table cell and auxiliary qubit, exact block-channel equality
# on the blank subspace and a nonblank negative control.
blank=[[F(1,2),F(1,2)],[F(1,2),F(1,2)]]
minus=[[F(1,2),-F(1,2)],[-F(1,2),F(1,2)]]
def kron(A,B):
    return [[A[i][j]*B[b][c] for j in range(len(A)) for c in range(len(B))]
            for i in range(len(A)) for b in range(len(B))]
def scaled(A,r): return [[x*r for x in a] for a in A]
def real_migrate(rho,z):
    aux=[[rho[2*z+i][2*z+j] for j in range(2)] for i in range(2)]
    return kron(blank,aux)
def fake_placeholder(rho,z):
    return scaled(rho,F(1,2))
for A in [blank,minus,[[F(1),F(0)],[F(0),F(0)]],[[F(1,3),0],[0,F(2,3)]]]:
    assert all(real_migrate(kron(blank,A),z)==fake_placeholder(kron(blank,A),z)
               for z in (0,1))
    assert any(real_migrate(kron(minus,A),z)!=fake_placeholder(kron(minus,A),z)
               for z in (0,1))

# The shadow migration preserves the represented fixed lookup table,
# hence also the XOR gate on every computational-basis input. Saving a
# value is not changing the genuine oracle at that location.
lookup_checks=0
for truth in product(range(2),repeat=4):
    for reads in product(range(4),repeat=3):
        for reset in product(range(2),repeat=3):
            base=list(truth)
            shadow={}
            for i,r in zip(reads,reset):
                v=shadow.get(i,base[i])
                shadow[i]=v
                base[i]=r
                for x,b in product(range(4),range(2)):
                    assert b^shadow.get(x,base[x])==b^truth[x]
                    lookup_checks+=1

# Exact sparse Fourier basis transition, measured/conditioned on
# arbitrary classical outcomes of an auxiliary register. Integer
# amplitudes use a common omitted normalization.
P={(x,y,0): 1-2*((x+y)%2) for x,y in product(range(4),range(2))}
basis_checks=0
addr_counts=[1,2,3,4] # arbitrary independent weighted address distribution
for depth in range(5):
    for m in (0,1):
        seen=Counter()
        for (x,y,tab),a in P.items():
            assert tab.bit_count()<=depth
            if ((x+y)%2)==m:
                seen[tab]+=a*a
        assert sum(w*sum(addr_counts[j] for j in range(4) if s&(1<<j))
                   for s,w in seen.items()) <= sum(seen.values())*depth*max(addr_counts)
        basis_checks+=len(seen)
    if depth==4:break
    Q=defaultdict(int)
    for (x,y,s),a in P.items():
        b=s^((1<<x) if y else 0)
        # Interfere different query paths with signed integer amplitudes.
        for r,z in product(range(4),range(2)):
            phase=(-1)**(((r&x).bit_count()+z*y)%2)
            Q[r,z,b]+=phase*a
    P={g:a for g,a in Q.items() if a}

# Affine address marginals/collisions conditioned on the complete fake
# measured transcript, which adaptively changes which maps are requested.
q=5
secrets=tuple(product(range(q),repeat=2))
views=0
for obs in product((0,1),repeat=6):
    obs0,obs1,obs2,obs3,obs4,obs5=obs
    # Explicit canonical labels provide prefix separation.
    M=[
      ("a", ((1,obs0),(0,0)), (obs1,obs2)),
      ("a", ((0,1),(0,0)), (obs3,obs4)),
      ("b" if obs4 else "a", ((1,0),(0,1)), (obs5,obs0)),
      ("a", ((1,obs0),(0,0)), (obs1,obs2)), # identical formal reuse
      ("d", ((0,0),(0,0)), (obs2,obs5)), # constant ordinary query
    ]
    def point(m,s):
        C,A,b=m
        return C,tuple((sum(x*y for x,y in zip(row,s))+c)%q for row,c in zip(A,b))
    U=tuple(set(m for m in M if any(a for row in m[1] for a in row)))
    for i,m in enumerate(U):
        points=Counter(point(m,s) for s in secrets)
        assert max(points.values())<=q
        for m2 in U[:i]:
            distinct=sum(point(m,s)==point(m2,s) for s in secrets)
            assert distinct<=q
    changed=Counter()
    for sec in secrets:
        for pos in {point(m,sec) for m in U}|{("challenge",sec)}:
            changed[pos]+=1
    assert max(changed.values()) <= len(U)*q+1
    assert all(changed["challenge",sec]==1 for sec in secrets)
    views+=1
print('PASS exact read/reset channel controls;',lookup_checks,'fixed-table basis checks;',
      basis_checks,'sparse Fourier conditioned basis supports;',views,
      'adaptive transcript affine-hit/collision controls')
