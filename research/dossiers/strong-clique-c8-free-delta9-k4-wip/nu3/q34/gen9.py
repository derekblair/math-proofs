# regenerate the level-9 steps without the disconnection outcome (native, Neon review pending)
import json
from genq import step, C5, C6
D = json.load(open('q34data.json'))
for tag, th, Emax, cores in [('9a', 16, 21, C5 + C6), ('9b', 22, 23, C5)]:
    Ln = []
    W = step(8, th, Emax, cores, D['L']['8'], False, Ln)
    D['W'][tag] = W; D['L'][tag] = [x[0] for x in Ln]
    print(tag, 'classes', len(Ln), 'witnesses', sum(len(w) for w in W), flush=True)
json.dump(D, open('q34data.json', 'w'))
