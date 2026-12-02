from itertools import combinations
def graph(edges):
    g={}
    for u,v in edges:
        g.setdefault(u,set()).add(v); g.setdefault(v,set()).add(u)
    return g
def paths(g,u,v,P=()):
    if u==v:
        yield P+(v,)
        return
    for w in g.get(u,set())-set(P):
        yield from paths(g,w,v,P+(u,))
def shifts(edges, exterior):
    # Replace each actual exterior path independently by a fresh two-edge marker
    # path. Count scaffold edges by subtracting two per marker.
    es=list(edges)
    marks=[]
    for (u,v),marker in zip(exterior,'IJ'):
        es += [(u,marker),(marker,v)]
        marks.append(marker)
    g=graph(es)
    q=marks[0]
    oldcycle=set()
    for u in g[q]:
        g0=graph(e for e in es if set(e)!={q,u})
        oldcycle|={len(P)-2*len(marks) for P in paths(g0,q,u) if set(marks)<=set(P)}
    terminal={len(P)-2-2*len(marks) for P in paths(g,'a','b') if set(marks)<=set(P) and 'c' not in P}
    return oldcycle,terminal
old=['au','av','bw','bz','uw','vz','ac','bc','up','vq','wr','zs']
new=['01','02','12','03','34','35','45','1p','2q','4r','5s']
assert all(len(N)==3 for u,N in graph(new).items() if u.isdigit())
assert all(len(N)==1 for u,N in graph(new).items() if u in 'pqrs')
G=graph(new[:7])
assert {len(P)-1 for P in paths(G,'0','3')}=={1}
for pq,old_set,new_set in [
    ('pq',{4,6,7},{3,4}),('rs',{4,6,7},{3,4}),
    ('pr',{3,6,7},{5,6,7}),('qs',{3,6,7},{5,6,7}),
    ('ps',{5,6,8},{5,6,7}),('qr',{5,6,8},{5,6,7})]:
    assert shifts(old,[pq])[0]==old_set
    assert shifts(new,[pq])[0]==new_set
for F,C,N in [
    (['pq','rs'],{6,9},set()),
    (['pr','qs'],{8},{6,7,8}),
    (['ps','qr'],{6,8,9},{6,7,8})]:
    old_cyc, old_term=shifts(old,F)
    assert old_cyc==C and old_term<=C
    assert shifts(new,F)[0]==N
print('PASS: exact one-excursion and disjoint two-excursion offset tables; new degrees and bridge; old terminal profile excludes root c')
centers=['UV','Up','Uq','Vr','Vs']
for F in ['pq','rs']:
    assert shifts(centers,[F])[0]=={2}
for F in ['pr','qs','ps','qr']:
    assert shifts(centers,[F])[0]=={3}
    C,T=shifts(old,[F])
    assert 3 in C|T
assert shifts(centers,['pq','rs'])[0] == set()
assert shifts(centers,['pr','qs'])[0] == {4}
assert shifts(centers,['ps','qr'])[0] == {4}
print('PASS: two-center 2+2 comparator has only the stated disjoint offset')
D=lambda k:k>=4 and k&(k-1)==0
pairs=(('pq','rs'),('pr','qs'),('ps','qr'))
for kind,M in enumerate(pairs):
    c1,t1=shifts(old,[M[0]])
    s1=c1|t1
    t=({3,4}-s1).pop()
    assert {3,4}-s1=={t} and 2*t in shifts(old,M)[0]
mask={3,5,6,8}
allowed={p for p in range(3,16) if not any(D(p+s) for s in mask) and not any(D(p+16+s) for s in (6,8,9))}
assert allowed=={4,6,9,12,14,15}
spans={e for e in range(2,16) if 16-e in allowed and not D(e+1)}
assert spans=={2,4,10,12}
assert {(x,y) for x in spans for y in spans if x+y<=15 and 17-x-y in allowed}=={(4,4)}
assert {(x,y) for x in spans for y in spans if x+y>15 and x+y-13 in allowed}=={(10,12),(12,10)}
assert all(21-s-t not in allowed for s in range(1,4) for t in range(12,15) if t-s in spans)
# Explicit simple paths in the four forbidden vertex-1 chord combinations:
for z,w in [(3,[0,1,3,15]),(5,[0,1,5,4,3,15]),(11,[0,1]+list(range(11,2,-1))+[15]),(13,[0,1]+list(range(13,2,-1))+[15])]:
    assert len(w)==len(set(w)) and len(w)-1 not in allowed
    assert all(abs(a-b)==1 or {a,b} in ({1,z},{3,15}) for a,b in zip(w,w[1:]))
print('PASS: all three cap offsets; literal unmatched masks and Hamilton chord obstruction')

# Independent, forced-route-targeted 17-vertex check. No unrestricted
# two-pole candidate enumeration; check each optional chord separately.
av17={4,6,9,12,14,15,16}
neighbors_d={d for d in range(1,16) if 17-d in av17 and not D(d+2)}
assert neighbors_d=={1,3,5,8,11,13}
assert not any(d+1 in neighbors_d for d in neighbors_d)
base17=[(i,i+1) for i in range(15)]
ch17=[(i,j) for i,j in combinations(range(16),2) if j-i in spans]
rows=[]
for size in (3,4):
    for Z in combinations(range(16),size):
        if any(j-i not in neighbors_d-{1} for i,j in combinations(Z,2)): continue
        star=[(i,16) for i in Z]
        usable=[]
        for chord in ch17:
            if any(i in Z and i in chord for i in (0,15)): continue
            g=graph(base17+star+[chord])
            has4=any(len(g[i]&g[j])>=2 for i,j in combinations(g,2))
            if has4 or any(len(P)-1 not in av17 for P in paths(g,0,15)): continue
            usable.append(chord)
        misses=set(range(16))-set(Z)-{i for chord in usable for i in chord}
        assert misses, (Z,usable)
        rows.append((Z,min(misses)))
assert len(rows)==40
print('PASS: 40 one-off-path neighbor sets; every one has uncovered required chord vertex')
