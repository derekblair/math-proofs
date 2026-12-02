from forms import C,sig
from itertools import combinations
from functools import cache
from pathlib import Path

def orders(pre):
    full=(1<<len(pre))-1
    @cache
    def rec(mask):
        if mask==full:return 1
        return sum(rec(mask|1<<i) for i,p in enumerate(pre) if not(mask>>i&1) and p&mask==p)
    return rec(0)

def check(A,S,mask):
    D=[S[i] for i in range(len(S)) if mask>>i&1]; n=4+len(D)
    pre=[0]*n
    for a,b in A:pre[b]|=1<<a
    for z,(lo,hi) in enumerate(D,4):
        pre[z]=lo
        for a in range(4):
            if hi>>a&1:pre[a]|=1<<z
    tot=orders(pre)
    for a,b in combinations(range(n),2):
        p=pre[:];p[b]|=1<<a; v=orders(p)
        if tot<=3*v<=2*tot:return (a,b)
    raise RuntimeError((A,S,mask))
k=0
for j,A in enumerate(C):
    masks=[int(x) for x in Path(f'res{j}.txt').read_text().splitlines() if int(x).bit_count()==11]
    for mask in masks[:2]+masks[-2:]:
        check(A,sig(A),mask);k+=1
print('independent subset-DP samples:',k)
