# INDEP0AB xcheck.py: cross-check the Python rule implementation (rules70.fires) against the C one (a70 rule bitmask)
# on every W8-open vector ('W' lines) of a70 output.
import sys
sys.path.insert(0, 'src')
from rules70 import fires
EI = []
for i in range(7):
    for j in range(i + 1, 7): EI.append((i, j))
names = ['K13P', 'P3W', 'P5_Pair', 'P5P4_Pair', 'P4_Edge']
D = int(sys.argv[2]); agree = dis = 0
for line in open(sys.argv[1]):
    if not line.startswith('W '): continue
    t = line.split(); mask = int(t[2]); m = list(map(int, t[4:11])); rb = int(t[11])
    A = [[False] * 7 for _ in range(7)]
    for e, (i, j) in enumerate(EI):
        if mask >> e & 1: A[i][j] = A[j][i] = True
    cap = [D - sum(A[x]) for x in range(7)]
    f = set(fires(m, A, cap)); c = {names[b] for b in range(5) if rb >> b & 1}
    if f == c: agree += 1
    else: dis += 1; print('DISAGREE', mask, m, sorted(f), sorted(c))
print('agree', agree, 'disagree', dis)
