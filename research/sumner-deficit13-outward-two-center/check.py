from pathlib import Path
from math import comb
R=[0,1,2,7,26,107,458,2058,9498,44947,216598,1059952]
rows=Path('E0.txt').read_text().splitlines()
kv=rows[0].split(); summary=dict(zip(kv[::2],map(int,kv[1::2])))
assert summary=={'groups':82871,'failed':3387,'total':1686486,'old':308890,
                 'new':989438,'undecided':388158}
d=[1]+[0]*11
added=tail=0
for row in rows[1:]:
    n,x,y,z=map(int,row.split())
    e=[sum(d[j-k*n]*comb(R[n]+k-1,k) for k in range(j//n+1)) for j in range(12)]
    assert x==e[11]-d[11] and y+z<=x
    added+=y;tail+=z
    d=e
assert d[11]==summary['total'] and added==summary['new'] and tail==summary['undecided']
assert 36465300+added==37454738 and 38316397-37454738==861659
print('e0: exact largest-size orbit weights agree; added',added,'e0 remaining',tail)
