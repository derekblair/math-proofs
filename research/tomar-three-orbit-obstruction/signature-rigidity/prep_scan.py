from signature import *
import sys
W=json.load(open(sys.argv[1]))
raw=W.get('parallel')
if raw is None: raw=[W['T'][9*i:9*(i+1)] for i in range(13)]
T=sorted(tuple(sorted(t)) for C in raw for t in C)
ix={t:i for i,t in enumerate(T)}
B=[tuple(sorted(ix[tuple(sorted(t))]for t in C)) for C in raw]
assert all(len({u for t in C for u in t})==27 for C in raw)
F=Fixed(T,[])
Q=F.classes(range(117))
print(*F.TM)
for row in B:print(*row)
print(len(Q))
for row in Q:print(*row)
