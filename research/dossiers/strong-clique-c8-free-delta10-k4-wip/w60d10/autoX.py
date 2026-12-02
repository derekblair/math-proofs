#!/usr/bin/env python3
"""Drive buildM2.sh over S_BUILD.txt; on an over-cap K4D10X module, hand-split it with split6.py (logged in
overcap.log) and restart. Stops on a non-overcap failure or when the list is built. native, Neon review pending."""
import subprocess, re, time, os
K = '/workspace/research/STRC6/k4d10'; W = K + '/w60d10'; LOG = K + '/gen43cert/logs/buildM.log'
lst = W + '/S_BUILD.txt'
for it in range(60):
    n0 = len(open(LOG).read().split('\n'))
    r = subprocess.run([K + '/gen43cert/buildM2.sh', '@' + lst], cwd=K + '/gen43cert')
    new = open(LOG).read().split('\n')[n0 - 1:]
    if r.returncode == 0: print('done'); break
    st = [l for l in new if l.startswith('STOP')]
    m = re.match(r'STOP overcap (K4D10X\.(T\d+p*))$', st[-1]) if st else None
    if not m: print('fail', st); break
    mod = m.group(2)
    subprocess.run(['python3', W + '/split6.py', mod], check=True)
    L = open(lst).read().split(); i = L.index('K4D10X.' + mod); L.insert(i, 'K4D10X.' + mod + 'p')
    open(lst, 'w').write('\n'.join(L) + '\n')
    open(K + '/lean/notes/overcap.log', 'a').write(time.strftime('%Y-%m-%d %H:%M PST') + ' K4D10X.%s hand-split by autoX (%sp)\n' % (mod, mod))
