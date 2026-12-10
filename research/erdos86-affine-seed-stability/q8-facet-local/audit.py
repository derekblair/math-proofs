import json,sys
from pathlib import Path
from cube_model import assemble,facets,E7,verify_cube,maximum_connectors
source,mode=sys.argv[1:3]
known=[frozenset(map(tuple,S)) for S in json.loads(Path(source).read_text())]
all_candidates=set(); deterministic=set(); models={}
if mode=='ties':
    embeddings={}
    for H in known:
        for d in range(8):
            F,_=facets(H,d)
            for z in range(2):
                key=frozenset(F[z]),frozenset(F[1-z])
                embeddings.setdefault(key,set()).add((d,z))
    folded=0
    for line in Path(sys.argv[3]).read_text().splitlines():
        val,j,d,s,r,a,b,k,*data=map(int,line.split())
        G=frozenset(zip(data[::2],data[1::2]));verify_cube(G,val)
        F,C=facets(G,d); old,_=facets(known[j],d)
        assert F[1-s]==old[1-s] and len(F[s]-old[s])==k
        assert len(old[s]-F[s])==r
        assert old[s]-F[s]=={E7[i] for i in (a,b) if i>=0}
        key=frozenset(old[s]),frozenset(old[1-s])
        for axis,side in embeddings[key]:
            models[axis,frozenset(F[s^side]),frozenset(F[1^s^side])]=val
        folded+=len(embeddings[key])
        deterministic.add(G)
    for (d,A,B),val in models.items():
        size,sets=maximum_connectors((A,B));assert len(A)+len(B)+size==val
        for C in sets:
            G=assemble((A,B),C,d);verify_cube(G,val);all_candidates.add(G)
    novel=all_candidates-set(known)
    print(f'{folded} re-embedded hits, {len(deterministic)} deterministic candidates, {len(models)} axis/facet pairs, {len(all_candidates)} total optimal candidates, {len(novel)} new')
    Path(sys.argv[4]).write_text(json.dumps([sorted(G) for G in sorted(novel,key=lambda G:sorted(G))]))
else:
    assert mode=='connector'
    choices=0
    for G in known:
        for d in range(8):
            F,C=facets(G,d);size,sets=maximum_connectors(F)
            assert size==len(C)
            for T in sets:choices+=1;S=assemble(F,T,d);verify_cube(S);all_candidates.add(S)
    assert all_candidates==set(known)
    print(f'connector-only across {len(known)} states: {choices} choices, 0 new')
