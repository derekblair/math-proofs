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
