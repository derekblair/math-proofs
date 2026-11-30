"""Exact physical orbits for the three extra shared rank-predicate types."""
from collections import Counter
from functools import reduce
from itertools import combinations,permutations
from atlas_transport import I, decode, key
from rank_symmetry import tag_maps
from exception import rooted, profile
from affine_small import cert
from pathlib import Path
import json,sys

PATTERNS = (
    ('4', (0,1), ((0,1),(0,2),(0,3),(1,2),(1,4)), 14, ((3,3),(4,11))),
    ('8', (0,4), ((0,1),(0,2),(0,3),(1,4),(2,4)), 12, ((3,2),(4,10))),
    ('10',(0,4), ((0,1),(0,2),(0,3),(1,4),(4,5)), 12, ((3,4),(4,8))),
)

def tag_bijection(E,rare):
    """Preserve named K4 tags and the two designated boundary tag pairs."""
    old=I[1]; O=[v for v in range(6) if v not in rare]; Q=[None]*10
    for i,e in enumerate(old):
        if e[0]>=2:Q[i]=E.index(tuple(O[v-2] for v in e))
    for j,r in enumerate(rare):
        R=[i for i,e in enumerate(E) if r in e and (not j or rare[0] not in e)]
        U=[i for i,e in enumerate(old) if j in e]
        assert len(U)==len(R)==2
        for u,v in zip(U,R):Q[u]=v
    assert sorted(Q)==list(range(10))
    return Q

def candidates(atlases):
    here=Path(__file__).parent
    raw=(here/'ALL-SHORT-TYPE.row').read_text()
    G,T,L=decode(raw)
    assert L.count(1)==1 and L.count(0)==16
    A=tag_maps(I[1]); C=[]
    for path in atlases:
        opts=[decode(s) for s in open(path) if s.startswith('TYPE ') and s.split()[-17:].count('2')==0]
        assert len(opts)==1 and key(*opts[0],A)==key(G,T,L,A)
    for shape,rare,missing,want,hist in PATTERNS:
        E=[e for e in combinations(range(6),2) if e not in missing]
        def fix(p,e):return tuple(sorted(p[j] for j in e))
        P=[tuple(E.index(fix(p,e)) for e in E) for p in permutations(range(6))
           if {fix(p,e) for e in E}==set(E)]
        assert len(P)==2
        Q=tag_bijection(E,rare)
        words=set()
        for a in A:
            f=[(u,Q[a[i]]) for u,i in T]
            words.add(min({rooted(G,[(u,E[p[i]]) for u,i in f],L) for p in P},key=str))
        assert len(words)==want
        H=Counter()
        for w in sorted(words,key=str):
            for c in (1,2,3):
                target=frozenset(t for t in range(4096) if
                                 reduce(int.__xor__,(t>>(2*j)&3 for j in range(6)))==c)
                assert profile(w,c)==target
            R=cert(w,6); H[len(R)]+=1
            C.append(('Type '+shape,6,w,R))
        assert tuple(sorted(H.items()))==hist
    return json.loads(json.dumps(C))

if __name__=='__main__':
    C=candidates(sys.argv[2:])
    if sys.argv[1]=='--generate':
        json.dump(C,sys.stdout,indent=0)
    else:
        assert C==json.load(open(sys.argv[1]))
        print('matched physical stencils',[(x,n) for x,_,_,n,_ in PATTERNS],
              'all 38 have 1024 outputs at every individual stem')
