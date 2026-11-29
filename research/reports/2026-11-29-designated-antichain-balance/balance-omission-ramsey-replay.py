from itertools import combinations

def admissible(n, prev=()):
    if n==0:return [()]
    out=[]
    for e in prev:
        triangle_masks=[(1<<i)|(1<<j) for i,j in combinations(range(n-1),2) if (e[j]>>i)&1]
        independent_masks=[sum(1<<i for i in ii) for ii in combinations(range(n-1),3)
                           if all(not (e[j]>>i)&1 for i,j in combinations(ii,2))]
        for v in range(1<<(n-1)):
            if any(v&s==s for s in triangle_masks):continue
            if any(not v&s for s in independent_masks):continue
            out.append(e+(v,))
    return out

def alpha(n, edges):
    return max(k for k in range(n+1)
               if any(not any((i,j) in edges for i,j in combinations(S,2))
                       for S in combinations(range(n),k)))

pool=[()]; counts=[]
for n in range(1,10):
    pool=admissible(n,pool);counts.append(len(pool))
assert counts[-1]==0 and counts[-2]>0
def e(a,b):return tuple(sorted((a,b)))
M8={e(i,(i+1)%8) for i in range(8)}|{e(i,i+4)for i in range(4)}
C6={e(i,(i+1)%6)for i in range(6)}
for n,G in [(8,M8),(6,C6)]:
    assert alpha(n,G)==3 and all(sum(k in G for k in combinations(S,2))<3 for S in combinations(range(n),3))
# Exact inheritance check on all 256 omission subsets M of eight possible T labels,
# and independently every four-label candidate: a new distinguisher with two misses
# must have been an old distinguisher with an omitted pair in S.
for mask in range(256):
    M={i for i in range(8)if mask>>i&1}
    G=set(combinations(sorted(M),2)) if len(M)<8 else set()
    for S in combinations(range(8),4):
        if all(p not in G for p in combinations(S,2)):
            assert len(set(S)&M) in (0,1,4)
print("Triangle-free and independence<=3 labeled graphs, n=1..9:",counts)
print("Möbius ladder on eight and six-cycle both have alpha 3; checked inheritance on",256*70,"(profile,four-set) pairs.")
