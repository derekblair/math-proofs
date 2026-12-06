import random,collections,sys,re
from sampler import *
from gt import *
from run import run_lab
rng=random.Random(99); st=collections.Counter()
for i in range(250):
    F=rng.choice(Fclasses); name=rng.choice(list(sparseQ)); CQ=sparseQ[name]; D=rng.choice([5,6,7,8,10])
    I=sample(F,CQ,nq_of(CQ),rng.randint(4,12),D,rng,steps=300)
    if I is None: continue
    n=I.nvec()
    for i in range(4):
        m=list(n); m[i]+=1
        s,out=run_lab(CQ,F,m,D=D)
        if s=='EXT': st['EXT']+=1
        elif s=='CLOSED':
            # which rules suffice: rerun with R3 off / R5 off
            a=run_lab(CQ,F,m,flags="111011",D=D)[0]; b=run_lab(CQ,F,m,flags="111110",D=D)[0]
            c=run_lab(CQ,F,m,flags="111010",D=D)[0]
            st['closed R3off=%s R5off=%s both=%s'%(a,b,c)]+=1
print(dict(st))
