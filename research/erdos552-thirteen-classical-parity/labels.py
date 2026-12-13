import json
from pathlib import Path
A=json.loads(Path('REPLAY.log').read_text().splitlines()[0])
tables=[
 (1, '05 06 14 16 23 25 35 46 56', [2,3,5,6,4,1,0], '12 13 24 34'),
 (2, '05 06 14 16 23 25 34 46 56', [2,4,5,6,3,1,0], '03 12'),
 (4, '05 06 14 16 23 25 34 35 46', [4,2,6,3,0,5,1], '12 15 26'),
]
def trans(s,p):
    return {tuple(sorted((p[int(t[0])],p[int(t[1])]))) for t in s.split()}
for j,E,p,F in tables:
    assert trans(E,p)=={tuple(t) for t in A[j]['E']}
    assert trans(F,p)=={tuple(t) for t in A[j]['far']}
print('Verified all three edge and far-pair relabelings')
