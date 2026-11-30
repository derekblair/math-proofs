"""Independent finite controls for the rook-quorum theorem, no cryptographic service."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb, factorial

def roster(q):
    return [sum(1<<(i*q+j) for i,j in zip(I,Jp))
        for g in range(q+1) for I in combinations(range(q),g)
        for J in combinations(range(q),g) for Jp in permutations(J)]

def matching_dp(q,mask):
    # Independently form feasible used-column bitmasks row by row.
    v=1
    cols=(1<<q)-1
    for i in range(q):
        row=(mask>>(q*i))&cols
        p=v
        while p:
            m=(p&-p).bit_length()-1
            p &= p-1
            w=row & ~m
            while w:
                b=w&-w
                v |= 1<<(m|b)
                w &= w-1
    mmax=0
    while v:
        mmax=max(mmax,((v&-v).bit_length()-1).bit_count())
        v &= v-1
    return mmax

def line_masks(q):
    return [sum(1<<(q*i+j) for j in range(q)) for i in range(q)]+[
        sum(1<<(q*i+j) for i in range(q)) for j in range(q)]

def mask_union(seq):
    m=0
    for x in seq: m|=x
    return m

for q in range(2,5):
    W=roster(q)
    by=[[w for w in W if w.bit_count()==k]for k in range(q+1)]
    for g in range(q+1):
        assert len(by[g])==len(set(by[g]))==comb(q,g)**2*factorial(g)
    U=(1<<(q*q))-1
    V=[]
    counts=Counter()
    for X in range(U+1):
        m=matching_dp(q,X)
        V.append(m)
        counts[m]+=1
        for g in range(1,q+1):
            # Directly minimize number of ACK cells on each literal grant
            # matching, no use of matching-augmentation lemma here.
            c=min((w & (U^X)).bit_count() for w in by[g])
            assert c==max(0,g-m)
    for k in range(q+1):
        n=max(X.bit_count() for X in range(U+1) if V[X]<=k)
        assert n==k*q
    lines=line_masks(q)
    cases=0
    # All possible silent unions whose total line count allows a cut.
    # For a fixed silence pattern, enumerate every un-ACKed superset.
    for k in range(q):
        for a in range(k+1):
            for b in range(k-a+1):
                for I,J in product(combinations(range(q),a),combinations(range(q),b)):
                    D=mask_union([lines[i] for i in I]+[lines[q+j]for j in J])
                    A=U^D
                    best=0
                    x=A
                    while True:
                        if V[D|x]<=k:
                            best=max(best,(D|x).bit_count())
                        if not x:
                            break
                        x=(x-1)&A
                    m=min(a,b)
                    assert U.bit_count()-best==q*(q-k)+m*(k-m)
                    cases+=1
    # Check augmentation by choosing actual line unions, not assumed bound.
    aug=0
    if q<=3:
        for a in range(q+1):
            L={mask_union(S) for S in combinations(lines,a)}
            for X in range(U+1):
                assert max(V[X|l] for l in L)==min(q,V[X]+a)
                aug+=1
    # Clause family minimality/qualified-set equivalence.
    nclause=0
    if q<=3:
        for g in range(1,q+1):
            C={mask_union(S) for S in combinations(lines,g-1)}
            assert len(C)==comb(2*q,g-1)
            for X in range(U+1):
                assert all(X & (U^a) for a in C)==(V[X]>=g)
            for a in C:
                assert V[a]==g-1
                assert all(V[a|b]==g for b in (1<<i for i in range(q*q)) if not a&b)
            nclause+=len(C)
    print(q,"states",U+1,"matching histogram",sorted(counts.items()),
        "silent cuts",cases,"literal line augmentation",aug,"exact CNF minima",nclause)

# Two-bit perfect-sharing check for q=2,g=2: enumerate XOR splits
# into four independently located clauses, conditioned on all secret values.
L=line_masks(2)
for S in range(16):
    seen=sorted(i for i,l in enumerate(L) if S & (15^l))
    answers={}
    for R in range(4):
        h=Counter()
        for a,b,c in product(range(4),repeat=3):
            v=(a,b,c,R^a^b^c)
            h[tuple(v[i] for i in seen)]+=1
        answers[R]=h
    if len(seen)<4:
        assert all(answers[R]==answers[0] for R in range(4))
    else:
        assert len(set().union(*(set(z) for z in answers.values())))==256
print("toy ramp-free perfect secrecy for every 2x2 subset PASS")

q,b,t,s,g=8,1,0,1,7
k=g-b-t-s-1
r=q*(q-k)
assert (k,r,q*q+b*q+s+1-r)==(4,32,42)
assert q*q+b*q+s+1-g > q*q-b*q
print("8x8 exact grant, ACK, uniform grant at same ACK",g,r,42)
print("active DNF mask-records",g,"DNF terms",comb(q,g)**2*factorial(g),
      "CNF clauses",comb(2*q,g-1),"CNF records per trustee",comb(2*q-2,g-1))
print("PASS")
