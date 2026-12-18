from itertools import combinations, permutations
E=tuple(combinations(range(6),2))[1:]
P=[tuple(E.index(tuple(sorted((p[a],p[b])))) for a,b in E)
    for aa in ((0,1),(1,0)) for oo in permutations(range(2,6)) for p in [aa+oo]]
def step(w,p):
 a,b,k=w
 x,y=p[a],p[b]
 return (x,y,1) if k else (min(x,y),max(x,y),0)
G=[g for a,b in combinations(range(14),2) for g in ((a,b,0),(a,b,1),(b,a,1))]
S=set()
for a,b in combinations(G,2):
 if set(a[:2])&set(b[:2]):continue
 S.add(min(tuple(sorted((step(a,p),step(b,p)))) for p in P))
print('orbits:',len(S))
for i in range(3):print(i,sum(a[2]+b[2]==i for a,b in S))
with open('ALL.in','w') as out:
 for a,b in sorted(S):print(*a,*b,file=out)
