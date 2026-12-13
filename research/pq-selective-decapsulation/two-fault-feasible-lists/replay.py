from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction

def mul(a,b):
    r=0
    for _ in range(4):
        if b&1:r^=a
        b>>=1; a<<=1
        if a&16:a^=19
    return r
G=range(16)
M=[[mul(a,b) for b in G] for a in G]
inv=[0]+[M[a].index(1) for a in range(1,16)]
def poly_mul(P,Q):
    R=[0]*(len(P)+len(Q)-1)
    for i,p in enumerate(P):
        for j,q in enumerate(Q):
            R[i+j]^=M[p][q]
    return R
def ev(P,x):
    r=0
    for p in P[::-1]: r=M[r][x]^p
    return r
def from_values(xs,ys):
    P=[0]*len(xs)
    for i,(x,y) in enumerate(zip(xs,ys)):
        Q=[1]
        for j,z in enumerate(xs):
            if i!=j: Q=poly_mul(Q,[z,1])
        scale=M[y][inv[ev(Q,x)]]
        for j,z in enumerate(Q): P[j]^=M[scale][z]
    return tuple(P)
def matchings(A):
    if not A:
        yield ()
    else:
        for j in range(1,len(A)):
            for rest in matchings(A[1:j]+A[j+1:]):
                yield ((A[0],A[j]),)+rest
labels=(0,1,2,3,8,15)
def determinant(pairs,labels):
    (a,b),(c,d),(e,f)=[(labels[i]^labels[j],M[labels[i]][labels[j]]) for i,j in pairs]
    return M[a^c][b^f]^M[a^e][b^d]
dets=[determinant(p,labels) for p in matchings(tuple(range(6)))]
assert dets==[7,1,6,15,12,3,8,2,10,13,4,9,5,11,14]
def six_block_cover():
    p=[(0,1),(2,3),(4,5)]
    return [set((*a,j)) for a,b in zip(p,p[1:]+p[:1]) for j in b]
blocks=six_block_cover()
assert len(blocks)==6 and all(any(set(x)<=s for s in blocks) for x in combinations(range(6),2))
five_blocks=[{0,1,2},{0,3,4},{1,3,4},{2,3,4}]
assert all(any(set(x)<=s for s in five_blocks) for x in combinations(range(5),2))
def audit(label,target,blocks,wants):
    n=len(label); unknown=list(range(target,n)); d=n-target
    # Systematic parity check: residual after interpolation through fixed pivots.
    vectors=[]
    for i in range(n):
        word=tuple(int(i==j) for j in range(n))
        p=from_values(label[:target],word[:target])
        vectors.append(tuple(word[j]^ev(p,label[j]) for j in unknown))
    def syndrome(w):
        z=[0]*d
        for a,row in zip(w,vectors):
            for j,v in enumerate(row):z[j]^=M[a][v]
        return tuple(z)
    table=defaultdict(list)
    for length in range(3):
        for pos in combinations(range(n),length):
            for vals in product(range(1,16),repeat=length):
                w=[0]*n
                for i,v in zip(pos,vals):w[i]=v
                table[syndrome(w)].append(tuple(w))
    # Cross-check by direct subset interpolation, where each y=(0...,syndrome).
    subsets=[tuple(set(range(n))-B) for B in blocks]
    invcols=[]
    for X in subsets:
        xs=tuple(label[i] for i in X)
        invcols.append((X,tuple(from_values(xs,tuple(int(i==j) for j in range(target))) for i in range(target))))
    def decode(y):
        lists=set()
        for X,cols in invcols:
            p=[0]*target
            for i,row in zip(X,cols):
                for j,x in enumerate(row):p[j]^=M[y[i]][x]
            if sum(ev(p,x)!=v for x,v in zip(label,y))<=2:
                lists.add(tuple(p))
        return lists
    for syn in product(G,repeat=d):
        y=(0,)*target+syn
        expect=set()
        for e in table.get(syn,()):
            v=tuple(a^b for a,b in zip(y,e))
            p=from_values(label[:target],v[:target])
            assert all(ev(p,x)==a for x,a in zip(label,v))
            expect.add(p)
        got=decode(y)
        assert got==expect
        assert len(got)==len({p[1:] for p in got})
    assert max(map(len,table.values()))==wants
    for v in table.values():
        if any(sum(a!=0 for a in w)<=1 for w in v) and n==target+3:
            assert len(v)==1
    print(f'PASS n={n}, t={target}, eval={label}: all {16**d} syndromes; list sizes {dict(sorted(Counter(map(len,table.values())).items()))}, maximal {wants}')
audit(labels,3,blocks,2)
audit((0,1,2,3,4,5),3,blocks,3)
audit(labels[:-1],2,five_blocks,2)
audit(labels[:-1],3,[set(B) for B in combinations(range(5),2)],10)
assert 5*1088+2*32+17==5521
assert 5*1088+3*32+16==5552
assert 6*1088+3*32+16==6640
assert 6*1088+4*32==6656
target=Fraction(1,2**128)
def rejection(d,n):
    prob=Fraction(1,2**d)*(1-Fraction(1,2**256))
    return 1-(1-prob)**(n-1)
assert rejection(132,10) <= target < rejection(131,10)
assert rejection(128,2) <= target < rejection(127,2)
print('PASS exact fixed-fault tag thresholds (132 bits for 10 candidates, 128 bits for 2) and byte counts')
# A genuine two-error input whose unfiltered six-profile confirmation
# unnecessarily checks six distinct interpolation addresses.
profiles=[tuple(set(range(6))-B) for B in blocks]
for i,j in combinations(range(6),2):
    if sum(i in B and j in B for B in blocks)!=1:
        continue
    for a,b in product(range(1,16), repeat=2):
        y=[0]*6;y[i]=a;y[j]=b
        cand={from_values(tuple(labels[k] for k in S),tuple(y[k] for k in S)) for S in profiles}
        if len({p[1:] for p in cand})==6:
            break
    else:
        continue
    break
else:
    raise AssertionError("missing six-profile control")
feas=[p for p in cand if sum(ev(p,x)!=v for x,v in zip(labels,y))<=2]
assert len(feas)==1 and feas[0]==(0,0,0)
assert rejection(129,3) <= target < rejection(128,3)
assert rejection(131,6) <= target < rejection(130,6)
print(f'PASS genuine y={tuple(y)}; unfiltered 6 distinct pre-keys, filtered 1; 3/6-pre-key tag checks.')
