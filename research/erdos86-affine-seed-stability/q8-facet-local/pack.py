import json,sys
from pathlib import Path
from cube_model import facets,EIDX,verify_cube
Gs=[frozenset(map(tuple,S)) for S in json.loads(Path(sys.argv[1]).read_text())]
cases={}
for j,G in enumerate(Gs):
    verify_cube(G)
    for d in range(8):
        F,_=facets(G,d)
        F=[tuple(sorted(EIDX[e] for e in X)) for X in F]
        for side in range(2):
            cases.setdefault((F[side],F[1-side]),(j,d,side))
for (A,B),(j,d,s) in cases.items():print(j,d,s,len(A),len(B),*A,*B)
