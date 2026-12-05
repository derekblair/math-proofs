# [HP] K=6 rainbow carriers with X0 u X1 = affine Hill cap H (112). For z outside H, M_z = pairs {h,h'} in H with h+h'+z=0.
# Need X2 (outside H): cap, no line X2-X2-H, union of M_z (z in X2) bipartite w.r.t. the split X0/X1. Value (18,18,9): 2016+9|X2|.
import sys, itertools, numpy as np, random
sys.path.insert(0,'../refs/capset-constructions/code')
from hill import ingredients
P,Q1,Qm=ingredients(); H=sorted(P|Q1)
pts=list(itertools.product(range(3),repeat=6)); idx={p:i for i,p in enumerate(pts)}
neg3=lambda a,b: tuple((-a[k]-b[k])%3 for k in range(6))
Hs=set(H); Hi={h:i for i,h in enumerate(H)}
outside=[p for p in pts if p not in Hs]
M={z:[] for z in outside}
for i in range(len(H)):
    for j in range(i+1,len(H)):
        z=neg3(H[i],H[j]); 
        if z in M: M[z].append((i,j))
sizes=sorted(len(v) for v in M.values()); print('outside',len(outside),'|M_z| min/median/max',sizes[0],sizes[len(sizes)//2],sizes[-1], 'zeros',sizes.count(0))
col=[0 if H[i] in P else 1 for i in range(len(H))]
def allowed(col): return [z for z in outside if all(col[i]!=col[j] for i,j in M[z])]
A=allowed(col); print('Holden split P/Q1: allowed z',len(A),'Q-1 subset?',set(Qm)<=set(A))

# ---- ILS over Z ----
import time
zi={z:k for k,z in enumerate(outside)}
pairZZ=set()   # forbidden pairs: z+z'+h=0 for h in H, or z+z'+z''=0 handled dynamically
for a in range(len(outside)):
    for b in range(a+1,len(outside)):
        if neg3(outside[a],outside[b]) in Hs: pairZZ.add((a,b))
print('forbidden ZZ pairs',len(pairZZ))
forb={k:set() for k in range(len(outside))}
for a,b in pairZZ: forb[a].add(b); forb[b].add(a)
def bip_ok(Zl):
    par=list(range(112)); rel=[0]*112
    def find(x):
        r=0
        while par[x]!=x: r^=rel[x]; x=par[x]
        return x,r
    for k in Zl:
        for i,j in M[outside[k]]:
            (a,ra),(b,rb)=find(i),find(j)
            if a==b:
                if ra==rb: return False
            else: par[a]=b; rel[a]=ra^rb^1
    return True
def can_add(Zs,k):
    if forb[k]&Zs: return False
    z=outside[k]
    for k2 in Zs:
        t=neg3(z,outside[k2]); 
        if t in zi and zi[t] in Zs: return False
    return bip_ok(list(Zs)+[k])
def fill(Zs):
    c=list(range(len(outside))); random.shuffle(c)
    for k in c:
        if k not in Zs and can_add(Zs,k): Zs.add(k)
    return Zs
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
seed={zi[q] for q in Qm} if len(sys.argv)<4 else set(); Z=fill(set(seed)); best=set(Z); print('start',len(Z),flush=True)
t0=time.time()
while time.time()-t0<float(sys.argv[2]) if len(sys.argv)>2 else 300:
    Zn=set(Z)
    for _ in range(random.randint(1,6)): Zn.discard(random.choice(list(Zn)))
    Zn=fill(Zn)
    if len(Zn)>=len(Z): Z=Zn
    if len(Z)>len(best): best=set(Z); print('best',len(best),'value(18,18,9)=',2016+9*len(best),round(time.time()-t0),flush=True)
print('final',len(best)); open('/tmp/hp_hsplit_best.txt','w').write('\n'.join(map(str,sorted(best))))
