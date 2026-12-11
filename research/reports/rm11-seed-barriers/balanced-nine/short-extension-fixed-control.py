"""Independent scalar specification and exact CNF propagation for fixed sites."""
from collections import deque
from functools import reduce
from itertools import product
from operator import xor
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

S=(0,1,2,4,8,16,10,30,27,20)
X=((4,22,9,0,30),(5,23,28,24,20),(26,19,2,20,25),(26,31,24,15,13,30))
p=sum(1<<v for v in S)
here=Path(__file__).resolve().parent
def scalar(Z):
    c=lambda a,b:1-2*((a&b).bit_count()%2)
    maxcut=0; zeros=0
    for y,q in product(range(32),range(4)):
        A=sum(c(x,y) for x in S)
        V=sum(c(i,q)*c(x,y)*z for i in range(4) for x,z in enumerate(Z[i]))
        W=sum(c(i,q)*c(x,y)*abs(z) for i in range(4) for x,z in enumerate(Z[i]))
        if y:maxcut=max(maxcut,abs(A)+abs(W))
        zeros+=(A+V)%3==0
        zeros+=(A-V)%3==0
    return maxcut,zeros
def unit(filepath):
    with open(filepath) as f:
        _,_,nv,nc=f.readline().split()
        nv,nc=int(nv),int(nc)
        clauses=[tuple(map(int,line.split()[:-1])) for line in f]
    assert len(clauses)==nc
    occ=[[] for _ in range(2*nv+1)]
    idx=lambda v:2*abs(v)-(1 if v<0 else 0)
    alive=list(map(len,clauses))
    if not all(alive):return False
    q=deque()
    for j,C in enumerate(clauses):
        if len(C)==1:q.append(C[0])
        for x in C:occ[idx(x)].append(j)
    V=[0]*(nv+1)
    def val(x):return V[abs(x)]*(1 if x>0 else -1)
    while q:
        x=q.popleft()
        if val(x)<0:return False
        if val(x)>0:continue
        V[abs(x)]=1 if x>0 else -1
        for j in occ[idx(-x)]:
            alive[j]-=1
            if alive[j]==0:return False
            if alive[j]==1:
                q.append(next(l for l in clauses[j] if val(l)>=0))
    assert all(any(val(x)>0 for x in C) for C in clauses)
    return True
for ns,mask in enumerate((0,1,3,27)):
    word=list(X)
    trans=[reduce(xor,v) for v in word[:3]]
    trans.append(reduce(xor,trans))
    Z=[[0]*32 for _ in range(4)]
    for i,v in enumerate(word):
        for j,x in enumerate(v):
            Z[i][x^trans[i]]=1-2*((((i+j)%3==0)^(mask>>((i+j)%5)&1))!=0)
        if i<3 and sum(x<0 for x in Z[i])>2:Z[i]=[-x for x in Z[i]]
    W,n=scalar(Z)
    assert W==11 and all(sum(x<0 for x in r)<=2 for r in Z[:3])
    with TemporaryDirectory() as tmp:
        sites=Path(tmp)/'sites.txt';sites.write_text(repr(Z))
        for k,expected in ((n,True),(n-1,False)):
            cnf=Path(tmp)/'formula.cnf'
            run(['python3',str(here/'short-extension-cnf.py'),hex(p),'0',str(cnf),
                '--fix-sites',str(sites),'--budget',str(k),'--xor-normal','--sign-count'],check=True,capture_output=True)
            assert unit(cnf)==expected
    print('control',ns,'unsigned peak',W,'zeroes',n,'exact acceptance/rejection')
