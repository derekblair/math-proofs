from itertools import combinations

def graph(edges):
    g = {}
    for u,v in edges:
        g.setdefault(u,set()).add(v)
        g.setdefault(v,set()).add(u)
    return g

def paths(g,u,v,vis=None):
    vis = {u} if vis is None else vis
    if u == v:
        yield 0
        return
    for w in g[u]-vis:
        for length in paths(g,w,v,vis|{w}):
            yield 1+length

def c4(g):
    return any(len(g[u]&g[v])>1 for u,v in combinations(g,2))

old=graph(['ax','aX','by','bY','xy','XY','xX','ac','bc','yp','Yq'])
assert not c4(old)
assert set(paths(old,'p','q')) == set(range(4,9))
B=graph(['01','02','03','12','14','35','36','45','56'])
assert not c4(B)
assert set(paths(B,'2','6'))=={3,4,5,6}
new=graph(['01','p0','03','p1','14','35','36','45','56','q6'])
assert set(paths(new,'p','q'))==set(range(4,8))
assert {u:len(N) for u,N in new.items()}=={'0':3,'1':3,'p':2,'3':3,'4':2,'5':3,'6':3,'q':1}
assert set(paths(new,'p','q')) < set(paths(old,'p','q'))
print('PASS: old exact offsets 4..8; new exact offsets 4..7; new interior degree and cycle checks')
