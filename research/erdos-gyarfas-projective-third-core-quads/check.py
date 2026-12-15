from itertools import combinations_with_replacement
I=((0,0),(1,2),(2,6),(3,6),(3,14),(5,14))  # O,M,Ss,Sl,Es,El
def bound(d,t):
    return d+sum(I[v][0] for v in t),d+sum(I[v][1] for v in t)
def avoid(d,t):
    lo,hi=bound(d,t)
    return all(not lo<=p<=hi for p in (4,8,16,32,64))
def minus(a,b):
    q=list(a)
    for x in b:
        if x not in q:return None
        q.remove(x)
    return tuple(q)
A=(0,0,0,1); B=(0,1,1,3)
assert tuple(t for t in combinations_with_replacement(range(len(I)),4) if avoid(4,t))==(A,B)
assert bound(4,A)==(5,6) and bound(4,B)==(9,14)
mixed=minus(A,(0,1))+B
assert bound(6,mixed)==(11,16)

edges=((0,1),(1,1),(1,3),(0,3))
early={}
for e in edges:
    matched=tuple(2 if x==3 else x for x in e)
    left=minus(B,e)
    rows=[]
    for d in range(5,12):
        good=[]
        for t in combinations_with_replacement(range(len(I)),d):
            if minus(t,matched) is None:continue
            if avoid(d,t) and avoid(d+2,t+left):good.append(t)
        early[e,d]=good
        rows.append(len(good))
    print('B-edge',e,'neighbor types by d5..11',rows)
    threshold={(0,1):7,(1,1):9,(1,3):9,(0,3):11}[e]
    assert all(not early[e,d] for d in range(5,threshold))
    assert early[e,threshold]

assert early[(0,1),7]==[(0,0,0,0,0,1,3),(0,0,0,1,1,1,1)]
assert early[(0,1),8]==[(0,0,0,0,0,1,1,1)]
for d in (7,8):
    for t in early[(0,1),d]:
        lo,hi=bound(d+4,t+(1,3,1,3))
        assert lo<=32<=hi
        print('two B neighbors',d,t,'yields',lo,hi)
print('third-core quad checks pass')
