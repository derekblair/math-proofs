from itertools import combinations
T=tuple(range(6))
subsets=[(v,) for v in T]+list(combinations(T,2))
counts={}
def analyze(S):
    G={p for p in S if len(p)==2}
    independent=any(not any(e in G for e in combinations(I,2)) for I in combinations(T,4))
    profiles=[tuple(i for i,O in enumerate(S) if v in O) for v in T]
    twin=len(set(profiles))<6
    return independent,twin
for k in range(5):
    c=[0,0,0,0]
    for S in combinations(subsets,k):
        independent,twins=analyze(S)
        c[2*independent+twins]+=1
    assert c[0]==0
    counts[k]=c
example=((0,1),(2,3),(4,5),(0,2),(4,))
assert analyze(example)==(False,False)
print("Per size counts (neither, twin only, independent only, both):",counts)
print("Explicit five-type first obstruction to extractor:",example)
