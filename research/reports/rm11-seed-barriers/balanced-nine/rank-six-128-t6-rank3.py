from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
import numpy as np
import subprocess,tempfile,json
H=np.array([[(-1)**((a&b).bit_count()%2) for b in range(4)] for a in range(4)],dtype=int)
U=defaultdict(set);V=defaultdict(set)
for s in product((-8,0,8),(-12,-4,4,12),(-8,0,8),(-12,-4,4,12)):
 j=H@np.array(s)
 if (j%8).any():continue
 j//=4
 h0=s.count(0);h2=s.count(-4)+s.count(4)
 U[abs(j[0])].add((h0+2*h2,h0,*map(int,j[1:]**2//4)))
for s in product((-14,-6,2,10),repeat=4):
 j=H@np.array(s)
 assert (j%8==0).all()
 j//=4;m=s.count(-6)+s.count(2)
 V[j[0]].add((m,*map(int,j[1:]**2//4),*map(int,j[1:]%3!=0)))
def model(cats,m,cfg):
 rows=[]
 for i,(r,j,n) in enumerate(cats):
    for u in U[j]:
     for v in V[r]:
        c,z,a,b,d=u
        k,e,f,g,x,y,w=v
        extra=(x,y,w) if (r+8)%3==0 else (0,0,0)
        rows.append((c,z,k,a+e,b+f,d+g,*extra,*(int(i==ii) for ii in range(len(cats)))))
 X=np.array(sorted(set(rows)),dtype=int).T
 vals=np.array([68-2*m,2,m,1024,1024,1024,*([2]*3 if cfg==2 else [0]*3),*(n for _,_,n in cats)])
 up=vals.copy();up[[1,6,7,8]]=64
 return X, vals, up

root=Path(__file__).resolve().parent
def roots():
 with tempfile.TemporaryDirectory() as td:
    exe=str(Path(td)/'root-bank')
    subprocess.run(['c++','-O3','-std=c++20',str(root/'rank-six-128-t6-root.cpp'),'-o',exe],check=True)
    Z=subprocess.check_output([exe],text=True).splitlines()
 for s in Z:
    c,n,*p=s.split()
    cats=[]
    for t in p:
        idx,k=map(int,t.split(':'))
        r,j=divmod(idx,4)
        cats.append((-14+2*r,2*j,k))
    yield int(c),int(n),tuple(cats)

D=json.loads((root/'rank-six-128-t6-rank3-certs.json').read_text())
bank=dict(D)
assert len(D)==len(bank)==14 and sorted(bank)==[1,3,4,7,9,10,*range(12,20)]
R=list(roots())
assert Counter(a for a,b,c in R)=={0:12,1:8,2:2}
assert sum(n for a,n,c in R if a==0)==211680
assert {sum(n for r,j,n in C if r==-2) for cfg,_,C in R if cfg==0}=={6,8}
for i,y in bank.items():
 cfg,n,C=R[i]
 assert cfg in (0,1)
 X,b,u=model(C,30,cfg)
 W=X.T.tolist()
 for j,q in enumerate(b):
    if q!=u[j]:W.append([-int(i==j) for i in range(len(b))])
 assert len(y)==len(b)
 assert all(sum(i*j for i,j in zip(r,y))>=0 for r in W)
 assert sum(int(i)*j for i,j in zip(b,y))<0
print('Verified fourteen exact moment separators')
