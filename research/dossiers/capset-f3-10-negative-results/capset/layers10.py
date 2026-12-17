# [HP] three-layer test for F3^10 = F3 x F3^9: layers A0,B,A2 caps in F3^9 with 0 notin A0+B+A2. Try A0=K, A2=g(K) for simple g.
import sys, itertools, numpy as np, csv
sys.path.insert(0,'.')
from hp_cap import enc
K=[tuple(int(v) for v in r) for r in list(csv.reader(open('../refs/capset-constructions/data/cap1104.csv')))[1:]]
w=3**np.arange(9); P=np.array(K)%3
def sumset_keys(A,B):
    s=set()
    for a in A: s.update((((a+B)%3)@w).tolist())
    return s
N=3**9
res=[]
gens={'id':lambda X:X,'neg':lambda X:(-X)%3}
for name,g in gens.items():
    A2=g(P); S=sumset_keys(P,A2); allowed=N-len(S)
    res.append((name,len(S),allowed))
print(res)
