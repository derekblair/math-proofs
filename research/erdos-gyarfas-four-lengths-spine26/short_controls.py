from itertools import combinations,product
import subprocess
from opt4_predicate import pow2 as D
S=[tuple(map(int,r.split())) for r in open('RAW25.txt') if int(r.split()[-1])<=12]
S=[p for p in S if len(set(b-a for a,b in zip(p,p[1:])))>1]
def weak(s):
    L=s[-1];delta={L-x for x in s};M=[set() for _ in range(L)]
    def record(group,i,j):
        for t in range(i,j):M[t].update(group)
    for i,j in combinations(range(L+1),2):
        d=j-i
        if d>=2 and d-1 in delta and not D(d+1):record((i,j),i,j)
        if any(e>0 and (d-e==2 or D(d-e)) and not D(2*d-e) for e in delta):record((i,j),i,j)
    for group in combinations(range(L+1),3):
        p=list(combinations(group,2))
        for Z in product(delta,repeat=3):
            W=[j-i-e for (i,j),e in zip(p,Z)]
            if any(w<2 or D(w+j-i) for w,(i,j) in zip(W,p)):continue
            X=[w-2 for w in W]
            if sum(X)%2 or any(2*x>sum(X) for x in X):continue
            for e,k,(i,j) in zip(Z,W,p):
                if e>0 and (k==2 or D(k)):record(group,i,j)
    return sum(len(M[p]|M[q])==L+1 for p in range((L+1)//2) for q in range(p,L))
W={r:weak(r) for r in S}
inpt=''.join(' '.join(map(str,r))+'\n' for r in S)
p=subprocess.run(['./support2'],input=inpt,text=True,capture_output=True,check=True)
got={}
for row in p.stdout.splitlines():
    a,b,c,d,e=map(int,row.split());got[a,b,c,d]=e
assert got=={r:v for r,v in W.items() if v}
print('Two-open-gap weak supports independently regenerated:',len(S),'domains')
