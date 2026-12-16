from itertools import combinations
P=list(combinations(range(5),2))
out=0
for M in range(1<<len(P)):
    E={uv for i,uv in enumerate(P) if M>>i&1}
    D=[[0 if i==j else 1 if tuple(sorted([i,j])) in E else 10 for j in range(5)] for i in range(5)]
    for k in range(5):
        for i in range(5):
            for j in range(5):D[i][j]=min(D[i][j],D[i][k]+D[k][j])
    if max(map(max,D))>=10:continue
    if not any(len({*ab,*cd})==4 and D[ab[0]][ab[1]]>=3 and D[cd[0]][cd[1]]>=3 for ab,cd in combinations(P,2)):continue
    out+=1
    assert len(E)==4 and sorted(sum(i in t for t in E) for i in range(5))==[1,1,2,2,2]
assert out==60
Q=[(0,2),(2,1),(0,3),(3,4),(4,1),(0,5),(5,6),(6,1)]
G={i:[t[1] if t[0]==i else t[0] for t in Q if i in t] for i in range(7)}
def paths(x,y,L):
    if x==y:return {len(L)-1}
    return set().union(*(paths(t,y,L+[t]) for t in G[x] if t not in L))
for x,y in [(3,5),(4,6),(3,6),(4,5)]:
    a=paths(x,y,[x]);assert 4 in a
    print(x,y,sorted(a))
print("PASS all 60 possible labelled auxiliary five-vertex graphs are paths")
