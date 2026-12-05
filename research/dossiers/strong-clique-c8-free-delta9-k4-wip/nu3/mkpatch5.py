# mkpatch5.py: nu3/patch_5/{Check,UpSpec}.lean (K4D9U5 witness-checked upEntries) from patch_6 by token mapping
# 6 -> 5 (U range), 36 -> 25 (uv pairs), 64 -> 32 (labels), UW6 -> UW5, K4D9U6/C6 -> U5/C5 (native, Neon review pending).
import re
for f in ('Check', 'UpSpec'):
    s = open('patch_6/%s.lean' % f).read()
    s = s.replace('K4D9U6', 'K4D9U5').replace('K4D9C6', 'K4D9C5').replace('UW6', 'UW5').replace('patch_6', 'patch_5')
    s = s.replace('genU(6)', 'genU(5)')
    s = re.sub(r'List\.range 6\b', 'List.range 5', s)
    s = re.sub(r'List\.range 36\b', 'List.range 25', s)
    s = re.sub(r'List\.range 64\b', 'List.range 32', s)
    s = re.sub(r'\buv / 6\b', 'uv / 5', s); s = re.sub(r'\buv % 6\b', 'uv % 5', s)
    s = re.sub(r'popc 6\b', 'popc 5', s)
    s = re.sub(r'< 6\b', '< 5', s)
    s = s.replace('9 - (5 - dF F x)', '9 - (4 - dF F x)')
    open('patch_5/%s.lean' % f, 'w').write(s)
    left = [l for l in s.splitlines() if re.search(r'\b(6|36|64)\b', l)]
    print(f, 'lines with 6/36/64 left:', len(left)); [print('   ', l[:140]) for l in left[:12]]
