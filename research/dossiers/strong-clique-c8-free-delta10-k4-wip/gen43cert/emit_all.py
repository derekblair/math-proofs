# Emit certificate modules for all 261 (4,3) vectors into lean/src/K4D10G/V/V<i>/ (native, Neon review pending).
# Writes V_LIST.txt (index name F m) and V_MODS.txt (vector dirs). Deterministic; regenerable.
import json, sys, os, types, subprocess
for n in ('ortools','ortools.sat','ortools.sat.python','ortools.sat.python.cp_model'): sys.modules[n]=types.ModuleType(n)
sys.modules['ortools.sat.python'].cp_model=sys.modules['ortools.sat.python.cp_model']
here = os.getcwd(); os.chdir('../search'); sys.path.insert(0, '.'); import gen43; os.chdir(here)
r = json.load(open('../search/ext43.json'))
out = os.environ.get('VOUT', '../lean/src/K4D10G/V'); os.makedirs(out, exist_ok=True)
lst = []; i = 0
for name, F, _, badv in r:
    if not badv: continue
    q, cq = gen43.QD[name]
    for m in badv:
        d = 'V%d' % i
        subprocess.run(['python3', 'emit.py', 'V.' + d, str(q), json.dumps(cq), json.dumps(F), json.dumps(m), '90',
                        os.path.join(out, d)], check=True, capture_output=True)
        lst.append('%d %s %s %s' % (i, name, json.dumps(F).replace(' ', ''), json.dumps(m).replace(' ', '')))
        i += 1
open(os.path.join(out, 'V_LIST.txt'), 'w').write('\n'.join(lst) + '\n')
print('emitted', i)
