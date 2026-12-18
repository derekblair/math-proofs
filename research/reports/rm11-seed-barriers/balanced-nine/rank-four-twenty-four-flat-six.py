from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
import runpy
R=runpy.run_path(str(Path(__file__).resolve().parent/'rank-four-twenty-four-defect-screen.py'))
A,Z,local=R['A'],R['Z'],R['local']
q10=defaultdict(set);q12=defaultdict(set)
for w,J in local():
    if w==10:
        active=tuple(a for a in A if J[a])
        q10[active].add(tuple(a for a in Z if J[a]))
    if w==12:
        active,=tuple(a for a in A if J[a])
        q12[active].add(tuple(a for a in Z if J[a]))
assert all(len(v)==1 for v in q10.values())
P=(4,5,6,7)
F=[z for z in range(1,16) if z not in P]

def colsign(A,balance):
    S=[(z,a) for z,a in A]
    coeff=[[a*(-1 if (z&b).bit_count()&1 else 1) for z,a in S] for b in range(16)]
    for sign in product((-1,1),repeat=len(S)):
        if balance and sum(x*s for x,s in zip(coeff[0],sign)):continue
        if all(sum(x*s for x,s in zip(c,sign)) in (0,-8,8) for c in coeff):
            return True
    return False

valid={}
for a in (0,1):
    for b in (0,1):
        B={n:set() for n in range(5)}
        for n in range(5):
            for ids in combinations(range(len(F)),n):
                if colsign([(z,2) for z in P if b]+[(F[i],4) for i in ids],a==0):
                    B[n].add(sum(1<<i for i in ids))
        valid[a,b]=B

c=Counter()
for row in sorted(q10):
    singles=[x for x in A if x not in row]
    act=next(iter(q10[row]))
    for T in product(*(sorted(q12[a]) for a in singles)):
        E=[16*(a in act)+16*sum(a in s for s in T) for a in Z]
        if any(e>(48 if a==0 else 64) for a,e in zip(Z,E)):continue
        c['energy']+=1
        C=[sum((a in s)<<i for i,s in enumerate(T)) for a in Z]
        Y=[valid[int(a!=0),int(a in act)][m.bit_count()] for a,m in zip(Z,C)]
        if any(not X for X in Y):continue
        c['each-col']+=1
        order=sorted(range(6),key=lambda i:min(len(X) for m,X in zip(C,Y) if m>>i&1))
        pos=[0]*6
        def dfs(i,taken,choices):
            if i==6:
                c['assignment']+=1
                print('possible',row,singles,T,tuple(F[b.bit_length()-1] for b in pos),flush=True)
                return
            u=order[i]
            for j in range(len(F)):
                b=1<<j
                if taken&b:continue
                nxt=[{v for v in V if bool(v&b)==bool(m>>u&1)} for V,m in zip(choices,C)]
                if not all(nxt):continue
                pos[u]=b;dfs(i+1,taken|b,nxt)
        dfs(0,0,Y)
assert c==Counter({'energy':15})
print(c)
