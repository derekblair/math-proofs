from itertools import combinations
ports='pqrs'
pairings=[(('p','q'),('r','s')),(('p','r'),('q','s')),(('p','s'),('q','r'))]
W={'pq':{4,6,7},'rs':{4,6,7},'pr':{3,6,7},'qs':{3,6,7},'ps':{3,5,6,8},'qr':{3,5,6,8}}
def routes(E,u,v,seen=()):
    if u==v:yield seen+(v,);return
    for a,b in E:
        w=b if a==u else a if b==u else None
        if w is not None and w not in seen:
            yield from routes(E,w,v,seen+(u,))
def slots(E,Z=()):
    # optional virtual marked edge of weight zero represents weld.
    P={ij:list(routes(E,*ij)) for ij in combinations(ports,2)}
    def cost(w):
        return sum(frozenset((a,b)) not in Z for a,b in zip(w,w[1:]))
    one={''.join(ij):{cost(w) for w in V} for ij,V in P.items()}
    two={L:{cost(v)+cost(w) for v in P[L[0]] for w in P[L[1]] if not set(v)&set(w)} for L in pairings}
    return one,two
count=0
for same in (1,2):
    col=dict(zip(ports,[(0,1,0,1),(0,1,1,0)][same-1]))
    opp=3-same
    for i,L in enumerate(pairings):
        (a,b),(c,d)=L
        e=[(a,b),(c,d)] if i==same else [(a,b),(c,'m'),('m',d)]
        z=() if i==same else (frozenset((a,b)),)
        one,two=slots(e,z)
        assert all((s+col[a]+col[b])%2 for a,b in one for s in one[a+b])
        assert two[L]=={2} and all(not two[J] for J in pairings if J!=L)
        count+=1
    tests=[(0,['pU','qU','UV','rV','sV'],()),
           (opp,[(pairings[opp][0][0],pairings[opp][0][1]),
                 (pairings[opp][1][0],'U'),(pairings[opp][1][1],'V'),'UV','UZ','VZ'],
            (frozenset(pairings[opp][0]),))]
    t,u=('r','s') if same==1 else ('s','r')
    tests.append((same,[('p','U'),('U','V'),('V',t),('U','q'),('q',u)],()))
    for idx,E,Z in tests:
        one,two=slots(E,Z)
        assert all((s+col[a]+col[b])%2 or s in W[a+b] for a,b in one for s in one[a+b])
        assert {s for s in two[pairings[idx]] if s%2==0}=={4}
        assert all(not two[J] for J in pairings if J!=pairings[idx])
        count+=1
print(f'PASS: {count} exact pairing scaffolds, actual disjoint route masks and color feasibility')
