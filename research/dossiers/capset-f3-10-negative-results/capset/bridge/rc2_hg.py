# [HP] exact weighted max independent set in hypergraph via RC2 MaxSAT
import sys,time
from pysat.examples.rc2 import RC2Stratified
from pysat.formula import WCNF
f=open(sys.argv[1]); nv,ne=map(int,f.readline().split()); W=list(map(int,f.readline().split()))
w=WCNF()
for i in range(nv): w.append([i+1],weight=W[i])
for l in f:
    a=list(map(int,l.split()))[1:]; w.append([-(x+1) for x in a])
t=time.time()
with RC2Stratified(w,solver='cd19') as r:
    m=r.compute(); sel=[i for i in range(nv) if m[i]>0]
    print('EXACT OPT',sum(W[i] for i in sel),'time',round(time.time()-t,1),flush=True)
    open(sys.argv[2],'w').write(' '.join(map(str,sel)))
