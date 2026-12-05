import csv, numpy as np, collections
from freedirs import load, normdir
A=load('../refs/capset-constructions/data/cap1104.csv'); n=9; w=3**np.arange(n)
mult=collections.Counter(); pairs=collections.defaultdict(list)
for i in range(len(A)-1):
    D=normdir((A[i+1:]-A[i])%3)@w
    for j,k in enumerate(D.tolist()):
        mult[k]+=1
        if len(pairs[k])<8: pairs[k].append((i,i+1+j))
h=collections.Counter(mult.values())
print('multiplicity histogram (mult:count) smallest:',sorted(h.items())[:15])
low=[k for k,c in mult.items() if c<=2]
print('dirs with mult<=2:',len(low))
# vertex involvement: for mult-1 dirs, which points
inv=collections.Counter()
for k in low:
    if mult[k]==1: a,b=pairs[k][0]; inv[a]+=1; inv[b]+=1
print('top points by #mult-1 directions they alone realise:',inv.most_common(10))
# check the 1184 solution composition
L=open('runs/pg9_s11.txt').read().split()[2:]
print('1184 sol: affine',sum(1 for s in L if s[0]=='1'),'infinite',sum(1 for s in L if s[0]=='0'))
