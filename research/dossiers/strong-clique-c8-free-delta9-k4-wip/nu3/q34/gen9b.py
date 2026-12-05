# regenerate the e in [22, 23] step (cores C5) into q34data.json (native, Neon review pending)
import json
from genq import step, C5
D = json.load(open('q34data.json'))
Ln = []
W = step(8, 22, 23, C5, D['L']['8'], True, Ln)
print('9b classes', len(Ln), 'witnesses', sum(len(w) for w in W))
assert not Ln
D['W']['9b'] = W; D['L']['9b'] = []
json.dump(D, open('q34data.json', 'w'))
