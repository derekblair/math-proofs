from itertools import product
from pathlib import Path
from runpy import run_path
import json

base=Path(__file__).resolve().parent
roots=[base.parent/'erdos-gyarfas-petersen-class-ten-wide-prime',base.parent/'petersen-class10-wide-publish']
replay=run_path(str(next(a for a in roots if a.is_dir())/'verify.py'))['replay']
charts=json.loads((base/'charts.json').read_text())
assert len(charts)==2
data=[replay(z)for z in charts]
P=7
for a,b,_,_ in data:
    assert all(v%P for v in a|b)

def works(data,v):
    A,B,C=v
    _,_,L,Q=data
    return all((-x*A+y*B)%P or (-x*B+y*C)%P for x,y in L) and all((x*A-y*B+z*C)%P for x,y,z in Q)

vectors=[v for v in product(range(P), repeat=3) if next((a for a in v if a),0)==1]
assert len(vectors)==57
tally=[0,0]
for A,B,C in vectors:
    for i,z in enumerate(data):
        if works(z,(A,B,C)) or works(z,(-C,-B,-A)):
            tally[i]+=1
            break
    else:
        raise AssertionError((A,B,C))
print('p=7: all 57 nonzero projective quartic functionals covered;',tally)
