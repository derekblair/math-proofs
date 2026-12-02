import random,collections,sys
from sampler import *
from gt import *
rng=random.Random(77); st=collections.Counter()
for i in range(int(sys.argv[1])):
    mode=sys.argv[2]
    F=rng.choice(Fclasses)
    if mode=='sparse': name=rng.choice(list(sparseQ)); CQ=sparseQ[name]; D=rng.choice([5,6,7,8,10])
    else: name=rng.choice(list(cq)); CQ=cq[name]; D=10
    nq=nq_of(CQ); I=sample(F,CQ,nq,rng.randint(4,12),D,rng,steps=300)
    if I is None: continue
    n=I.nvec(); lam=I.lam(); k=[sum((l>>u)&1 for l in lam) for u in range(4)]
    w=[n[u]-k[u] for u in range(4)]
    st['g']+=1
    if max(w)>=1: st['w>=1']+=1
    if max(w)>=2: st['w>=2']+=1
    if sum(1 for x in w if x>=1)>=2: st['two_u']+=1
    st['n_ge3_all']+= (min(n)>=3)
print(dict(st))
