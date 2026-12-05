"""Exact finite controls of a symbolic defensive model, no network or keys."""
from collections import Counter, defaultdict
from itertools import combinations, product

def powers(n):
    masks=[[] for _ in range(n+1)]
    for mask in range(1<<n):
        masks[mask.bit_count()].append(mask)
    return masks

n_parameters=0
n_comparisons=0
n_relations=0
for n in range(1,7):
    M=powers(n)
    U=(1<<n)-1
    for r in range(1,n+1):
        for f in range(n+1):
            for s in range(n-f+1):
                # Maximize by direct exhaustive distribution of transcript
                # roles. Previous honest exposure cannot be a Byzantine one.
                maxout=0
                for ack,fault,early in product(M[r],M[f],M[s]):
                    if fault & early:
                        continue
                    receivable=((U^ack)|fault|early).bit_count()
                    maxout=max(maxout,receivable)
                    n_comparisons+=1
                assert maxout==min(n,n-r+f+s)
                n_parameters+=1
                for g in range(f+s+1,n+1):
                    assert (maxout<g)==(g+r>n+f+s)
                    n_relations+=1
print("race",n_parameters,n_comparisons,n_relations)

neg_checks=0
for n in range(1,7):
    M=powers(n)
    U=(1<<n)-1
    for z in range(n+1):
        for f in range(n+1):
            possible=max(((U^neg)|fault).bit_count() for neg,fault in product(M[z],M[f]))
            assert possible==min(n,n-z+f)
            for g in range(f+1,n+1):
                assert (possible<g)==(z>=n+f-g+1)
                neg_checks+=1
print("negative certificates",neg_checks)

# GF(7) tiny algebraic check: 2 random low coefficients and 2 mask symbols.
# Check every visible subset through 3 (3 really may leak), and every 4-share
# reconstruction. The example in the proof uses a symbolic binary field.
q=7
n=6
all_rows=[]
for a in product(range(q),repeat=4):
    y=tuple(sum(k*pow(i,j,q) for j,k in enumerate(a))%q for i in range(1,n+1))
    all_rows.append((a[2:],y))
sizes={}
for t in range(5):
    for I in combinations(range(n),t):
        fibers=defaultdict(Counter)
        for k,y in all_rows:
            fibers[tuple(y[i] for i in I)][k]+=1
        assert len(fibers)==q**t
        if t<=2:
            assert all(len(k)==q**2 and set(k.values())=={q**(2-t)}
                       for k in fibers.values())
        if t==3:
            assert all(len(k)==q and set(k.values())=={1}
                       for k in fibers.values())
        if t==4:
            assert all(len(k)==1 and set(k.values())=={1}
                       for k in fibers.values())
        sizes[t]=len(fibers)
print("ramp exact images",sorted(sizes.items()))

# Count only ideal raw-share bits, with b an integer, no framing.
# n=16 f=2 s=1; maximize both available quorum sizes.
n,f,s,L=16,2,1,256
opts=[]
for r,g in product(range(1,n-f+1),repeat=2):
    p=n-r+f+s
    if p>=g:
        continue
    b=(L+g-p-1)//(g-p)
    # Field needs 16 distinguished nonzero points.
    b=max(b,5)
    opts.append((g*b,r,g,p,b))
assert min(opts)==(406,14,14,5,29)
assert (2*f+s+1)*L==1536
print("16-trustee exact min raw bits, revoke, grant, privacy, bits/share",min(opts))
print("PASS")
