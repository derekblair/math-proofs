import json
from pathlib import Path

def load(name):
    return json.loads(Path(name).read_text())
X=load('COMPACT.json')
assert X['classes']==30_950_745 and X['groups']==13_595_494
assert sum(X['classesByOutwardOrder'])==X['classes']
assert sum(X['groupsByOutwardOrder'])==X['groups']
assert X['raw'][12]==5_251_806 and X['inv'][12]==867_965
B=load('EXACT-BUCKET.json')
assert B['strict']==B['direct']==942_564 and B['groups']==B['directGroups']==484_200 and B['missedWeight']==0
A=load('LIVE-AUDIT.json')
assert sum(row['controls'] for row in A['checkedByT'].values())==12_000
assert A['differingLiteral']==873
A=load('TARGETED.json')
assert sum(row['controls'] for row in A['checkedByT'].values())==18_000
assert A['differingLiteral']==2532 and A['truncatedMisses']==17
P=load('PERTURB.json')
assert P['literalPerturbations']==13 and P['direct']==5 and len(P['shallow'])==6 and len(P['wides'])==2
assert not P['open']
assert {(tuple(r['hall']['demands']),r['h'],r['L'],r['checked']) for r in P['wides']}=={
    ((11,2,2,4),8,34,25096),((11,2,3,3),8,34,25096)}
print('Deficit-13 group inventory, weighted certified subclass, split audits and local residual controls agree.')
for i,count in [(3,1516186),(4,1168622),(5,1016286)]:
    b=load(f'BUCKET-{i}.json')
    assert b['strict']==b['direct']==count and b['missedWeight']==0
tail=load('SIZE-TWO-TAIL.json')
assert tail['strict']==tail['direct']==117087 and not tail['misses']
print('All four grouped buckets and the 117,087 literal small-branch tail are fully verified.')
