# [HP] For an affine cap A in AG(n,3): directions (projective points of PG(n-1,3)) not realised by A-A.
# PG(n,3) cap = A + D with D a cap in the hyperplane at infinity contained in the free directions. Then AG(n+1,3) >= 2(|A|+|D|).
import sys, csv, numpy as np
sys.path.insert(0,'.')
def load(path):
    return np.array([[int(v) for v in r] for r in list(csv.reader(open(path)))[1:]])%3
def normdir(V):  # canonical representative: first nonzero coord = 1
    V=V.copy()%3
    nz=(V!=0).argmax(axis=1)
    lead=V[np.arange(len(V)),nz]
    V[lead==2]=(2*V[lead==2])%3
    return V
def free_dirs(A):
    n=A.shape[1]; w=3**np.arange(n); used=set()
    for i in range(len(A)-1):
        D=normdir((A[i+1:]-A[i])%3); used.update((D@w).tolist())
    total=(3**n-1)//2
    allk=set(normdir(np.array([[(x//3**j)%3 for j in range(n)] for x in range(1,3**n)]))@w)
    return used, allk-used, total
for name,p in [('1104','../refs/capset-constructions/data/cap1104.csv'),('5744','../refs/capset-constructions/data/cap5744.csv')]:
    A=load(p); used,free,total=free_dirs(A)
    print(name,A.shape,'directions used',len(used),'free',len(free),'of',total, flush=True)
    np.save(f'/tmp/hp_free_{name}.npy',np.array(sorted(free)))
