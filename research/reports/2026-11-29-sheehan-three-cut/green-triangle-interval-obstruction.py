"""Exact replay of four-edge-connected obstructions to matched red intervals."""
from itertools import combinations,product
from collections import Counter
W=(0,1,0,2,1,3,2,0,2,3,1,3)
A=(0,1,2,3,6,7,8,9,5,4,10,11)

def und(u,v):return (min(u,v),max(u,v))
def edges(seq,cyclic):
    seq=list(seq)
    return {und(a,b) for a,b in zip(seq,seq[1:]+(seq[:1] if cyclic else []))}

def make(m):
    colors=[4*k+c for k in range(m) for c in W]
    for j in range(12,12*m,12):colors[j-1],colors[j]=colors[j],colors[j-1]
    n=len(colors)
    P={c:[] for c in set(colors)}
    for i,c in enumerate(colors):P[c].append(i)
    assert all(len(L)==3 for L in P.values())
    R=edges(range(n),True)
    G={und(a,b) for L in P.values() for a,b in combinations(L,2)}
    assert not R&G and len(R)==len(G)==n
    return colors,R,G

def connected(n,E):
    N=[[] for _ in range(n)]
    for u,v in E:N[u].append(v);N[v].append(u)
    S={0};Q=[0]
    while Q:
        for v in N[Q.pop()]:
            if v not in S:S.add(v);Q.append(v)
    return len(S)==n

def replay(m):
    C,R,G=make(m);n=len(C);all_edges=R|G
    for start in range(n):
        cnt=Counter()
        for k in range(n):
            cnt[C[(start+k)%n]]+=1
            assert any(x%2 for x in cnt.values()),(m,start,k+1,'matched interval')
            if k+1<n:assert any(x%3 for x in cnt.values()),(m,start,k+1,'2-edge cut')
    assert all(connected(n,all_edges-{e,f}) for e,f in combinations(all_edges,2)) if m<=4 else True
    if m<=8:
        B=set()
        for mask in product((0,1),repeat=m):
            Q=[12*j+x for j,b in enumerate(mask) for x in (A if b else range(12))]
            E=edges(Q,True);assert len(E)==n and E<=all_edges
            B.add(tuple(sorted(E)))
        assert len(B)==2**m
    return n*n

if __name__=="__main__":
    n=sum(replay(m) for m in range(2,13))
    print(n,'cyclic intervals checked, no matchable interval or (proper) triangle-closed interval')
    print('literal 2-edge deletions through 48 vertices; 508 distinct listed Hamilton cycles')
