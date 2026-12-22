from pathlib import Path
import json
def rows(name):
    return [list(map(int,l.split())) for l in Path(name).read_text().splitlines()]
for name,n,t in [('skew.log',27,141860364),('balanced0.log',16,744108),('balanced2.log',27,20881015)]:
    r=rows(name)
    assert len(r)==n and sum(l[2] for l in r)==t and all(not any(l[3:]) for l in r)
r=rows('balancedSingle.log')
assert len(r)==90 and tuple(map(sum,zip(*(l[2:] for l in r))))==(6494,193324,1064467,0)
r=[l.split() for l in Path('double.log').read_text().splitlines()]
assert len(r)==12 and sum(int(l[3]) for l in r)==193477
assert [(l[0],int(l[4])) for l in r if int(l[4])]==[('248,251,253,254',2160)]
R=[json.loads(l) for l in Path('resolved.jsonl').read_text().splitlines()]
assert len(R)==2 and all(l['syndromeCompatible']==0 and l['actual']==0 for l in R)
print('Exact geometry and sign-syndrome case counts match.')
