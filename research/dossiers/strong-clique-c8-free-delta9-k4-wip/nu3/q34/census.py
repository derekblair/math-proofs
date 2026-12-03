import sys, json
from qh import qhcert, g6
f = sys.argv[1]; out = []
for line in open(f):
    q, cq = g6(line); E = len(cq)
    Amax = max(a for a in range(10) if 3 * a < 40 - E)
    r = qhcert(q, cq, Amax)
    if r is None: out.append(dict(q=q, cq=cq, E=E, g6=line.strip()))
print(f, len(out)); json.dump(out, open(sys.argv[2], 'w'))
