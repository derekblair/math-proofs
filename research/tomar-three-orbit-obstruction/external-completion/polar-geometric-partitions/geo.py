exec(open('orbit.py').read().split('G=[reflect(r) for r in PP]')[0])
C=[tuple(map(int,x.split())) for x in Path('orbit0.txt').read_text().splitlines()]
ID={x:i for i,x in enumerate(C)}
G=[tuple(ID[tuple(sorted(p[x] for x in S))] for S in C) for p in map(reflect,PP[::12])]
covers0={tuple(sorted(map(int,x.split()))) for x in Path('geopart0.txt').read_text().splitlines()}
A=set();orb=[]
for v in sorted(covers0):
    if v in A:continue
    D={v};Q=deque([v])
    while Q:
        s=Q.popleft()
        for p in G:
            t=tuple(sorted(p[i] for i in s))
            if t not in D:D.add(t);Q.append(t)
    assert not A&D
    A|=D;orb.append((v,len(D),len(D&covers0)))
assert covers0<=A and sum(n for _,n,_ in orb)==3070*520//13
with open('geo-orbits.txt','w') as out:
    for v,n,c in orb:print(n,c,*v,file=out)
print('orbits:',len(orb),'counts:',Counter(n for _,n,_ in orb))
for v,n,c in orb:print(n,c,*v)
