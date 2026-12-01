from json import load
from collections import defaultdict,deque
from chain import chain_faces,check_edge_feet,profiles
from profile import C, ignore, refine
from rots66 import FACES

ORDER=(1,3,2,4,8,9,13,10,11,14,6,7,22,23,24,25,12,35,33,34,
       5,20,21,15,17,18,19,16,26,27,28,29,30,31,32,36)

def rename_by_walks(a,b):
    assert len(a)==len(b)
    pot={}
    back={}
    for f,g in zip(a,b):
        assert len(f)==len(g)
        for i,j in zip(f,g):
            assert pot.setdefault(i,j)==j
            assert back.setdefault(j,i)==i
    return pot

def edges(faces):
    return {tuple(sorted((a,b))) for f in faces for a,b in zip(f,f[1:]+f[:1])}

def canon(f):
    t=f.index(min(f))
    return tuple(f[t:]+f[:t])

def maxdepth(faces,n):
    E=edges(faces)
    g=defaultdict(set)
    for a,b in E:g[a].add(b);g[b].add(a)
    d={i:0 for i in range(n)}
    q=deque(d)
    while q:
        u=q.popleft()
        for v in g[u]-d.keys():
            d[v]=d[u]+1
            q.append(v)
    assert set(d)==set(g)
    return max(d.values())

def check():
    with open('figure_walks.json') as f:
        vectors=load(f)
    assert len(vectors)==36 and set(ORDER)==set(range(1,37))
    subwords=set()
    stat=[]
    for i,ex in zip(ORDER,vectors):
        w,r=C[i-1]
        assert tuple(map(len,ex['chain']))==w
        F=chain_faces(w)
        if i==12:
            # In the original drawing the 5th and 6th bounded chain
            # cells meet along a two-edge path. A polyhedral chain
            # must instead share its one spoke. The numerical ledger
            # uses the intrinsic HK 3.4(1) Case 2 chain.
            V=ex['chain']
            common=set(V[4])&set(V[5])
            assert len(common)==3
            shared=edges([V[4]])&edges([V[5]])
            assert len(shared)==2 and {v for e in shared for v in e}==common
            assert len(set.intersection(*(set(e) for e in shared)))==1
        else:
            iso=rename_by_walks(F,ex['chain'])
            assert {tuple(sorted((iso[a],iso[b]))) for a,b in edges(F)}==edges(ex['chain'])
        # Premium fully typed model agrees with ALL vector-bounded cells.
        if i in [29,30]:
            fs=FACES+([(6,10,11)] if i==30 else [])
            iso=rename_by_walks(fs[:5],ex['chain'])
            assert {canon([iso[a] for a in f]) for f in fs}=={canon(f) for f in ex['cells']}
        d=maxdepth(ex['cells'],len(w)+1)
        stat.append((i,d))
        for w0 in {w,refine.get(i,w)}:
            for a in range(len(w0)):
                for b in range(a+1,len(w0)+1):
                    subwords.add(w0[a:b])
    for w in subwords:
        check_edge_feet(w)
    print('PDF-vector reconstruction: 35 exact oriented chain matches; type 12 two-edge drawing anomaly verified')
    print('all premium cells match independent PDF-vector data')
    print('chain pair intersections/cubicity/hex edge feet and odd routes:',len(subwords),'subwords')
    print('all reconstructed full cluster radii:',sorted(stat))
    assert profiles(C[11][0])==list(range(11))
    print('intrinsic HK type 12 [0,10] increment interval independently reproduced')
    print('(6,3,6) corrected partial spectrum:',profiles((6,3,6)))
    assert profiles((6,3,6))==[0,1,3,4]

if __name__=='__main__':
    check()
