import json
from pathlib import Path
load=lambda name: json.loads(Path(name).read_text())
p10,p11,r,w=map(load,['profiles10.json','profiles11.json','no-cross-triple.json','six-block32-witnesses.json'])
assert len(p10)==42382 and len(p11)==72 and len(r)==len(w)==96
def digits(t):
    return [t%3,t//3%3,t//9]
def expand(profile,shift,t):
    return [(0,t,*[(x+y)%3 for x,y in zip(digits(s),digits(shift))])
            for s,n in zip(*profile) for _ in range(n)]
for z,((a,b,c,d,e),log) in enumerate(zip(r,w)):
    xs=expand(p10[a],b,0)+expand(p11[c],0,1)+expand(p11[d],e,2)
    assert log['z']==z and len(xs)==32 and len(xs[0])==5
    ii,ww=log['witness']['I'],log['witness']['w']
    assert len(ii)==len(set(ii))==len(ww)==6 and all(0<=x<32 for x in ii)
    assert all(0<=x<=2 for x in ww)
    for row in range(5):
        assert sorted((m-xs[j][row])%3 for j,m in zip(ii,ww))==[0,0,1,1,2,2]
print('96 literal six-column witnesses checked in all five rows')
