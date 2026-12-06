# vectors43.py: export the 4,888 (4,3) Aut(F)-orbit vectors of exp01/sweep43_r6.py (same generation code, executed up to
# the sweep loop, without running the sweep) to vectors43.json: key, e, Q name, q, cq, shape, F-class gi, F, m, sweep leaves.
# (k4d9 build B1; native, Neon review pending)
import json, os, sys
SRC = '/workspace/research/STRC6/k4d9/exp01/sweep43_r6.py'
code = open(SRC).read(); code = code[:code.index('# === exp01 (native): full (4,3) sweep')]
g = {'__name__': 'vectors43'}
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()): exec(compile(code, SRC, 'exec'), g)
sw = {}
for l in open('/workspace/research/STRC6/k4d9/exp01/sweep43_r6.jsonl'):
    x = json.loads(l); sw[x['key']] = x
out = []
for e in range(10, 17):
    for name, q, cq, shape, gi, F, m in g['all_orbits_43'][e]:
        key = f"{e}|{name}|{gi}|{','.join(map(str, m))}"
        s = sw[key]; assert s['status'] == 'CLOSED', key
        out.append({'key': key, 'e': e, 'Q': name, 'q': q, 'cq': [list(map(int, x)) for x in cq], 'shape': shape, 'gi': gi,
                    'F': sorted([list(x) for x in F]), 'm': list(m), 'leaves': s['leaves']})
assert len(out) == len(sw) == 4888, (len(out), len(sw))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vectors43.json'), 'w'))
print('vectors', len(out))
