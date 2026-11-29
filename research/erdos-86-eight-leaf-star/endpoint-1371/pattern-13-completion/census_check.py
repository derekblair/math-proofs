from collections import Counter
from itertools import permutations, product
import subprocess,sys
from bridges import contact_reps,orbit_representatives
from independent_extensions import census

actual=subprocess.check_output([sys.argv[1]],text=True).splitlines()
assert len(actual)==2
for m,expected in ((0,(79,25296)),(1,(399,45648))):
    W,_,_=census(m)
    P=[a+b for a,b in product(permutations(range(4)) if m==0 else (a+(3,) for a in permutations(range(3))),permutations(range(4,8)))]
    seen=set()
    for z in W:
        orbit={tuple(sorted(sum(1<<p[j] for j in range(8) if x>>j&1) for x in z)) for p in P}
        assert not (seen&orbit)
        seen|=orbit
    count=int(actual[m].split()[3])
    assert (len(W),len(seen))==expected and count==len(seen)
    print('m',m,'normalized supports',len(W),'distinct oriented supports',count)
    C,Q=contact_reps(m,0)
    assert (len(C),[z[0] for z,_ in Q if len(z)==1])==(24,[49]) if m==0 else (len(C),[z[0] for z,_ in Q if len(z)==1])==(34,[31,49,55,56])
assert [z for z,_ in orbit_representatives(1)]==[(),(19,),(25,),(25,26),(25,42)]
