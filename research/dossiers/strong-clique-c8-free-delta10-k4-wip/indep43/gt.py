import random,json,sys,time,collections,itertools
from sampler import *
from run import run_lab, cq
Fclasses=[[(1,2),(1,3),(2,3)],[(0,3),(1,3),(2,3)],[(0,1),(0,3),(1,2)],[(0,3),(1,2),(1,3),(2,3)],[(1,3),(2,3)],[(0,1),(2,3)],[(2,3)],[],[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3),(0,3)],[(0,1),(1,2),(2,3),(0,3),(0,2)],[(0,1),(1,2),(0,2)]]
sparseQ={'P3':[(0,1),(1,2)],'K3':[(0,1),(1,2),(0,2)],'C4':[(0,1),(1,2),(2,3),(0,3)],'K4':[(a,b) for a in range(4) for b in range(a+1,4)],
 'C5':[(i,(i+1)%5) for i in range(5)],'K5e':[(a,b) for a in range(5) for b in range(a+1,5) if (a,b)!=(0,1)],'P4':[(0,1),(1,2),(2,3)],'K1_3':[(0,1),(0,2),(0,3)],
 'C6':[(i,(i+1)%6) for i in range(6)],'K2':[(0,1)]}
def nq_of(CQ): return max(max(e) for e in CQ)+1
def trial(rng,mode,stats,log):
    F=rng.choice(Fclasses)
    if mode=='sparse':
        name=rng.choice(list(sparseQ)); CQ=sparseQ[name]; D=rng.choice([5,6,7,8,10])
    else:
        name=rng.choice(list(cq)); CQ=cq[name]; D=10
    nq=nq_of(CQ); nw=rng.randint(4,12)
    I=sample(F,CQ,nq,nw,D,rng,steps=rng.choice([200,500]))
    if I is None: stats['gen_fail']+=1; return
    chk=I.real_check()
    if chk!='ok': stats['BADGEN_'+chk]+=1; return
    n=I.nvec(); lam=I.lam()
    st,out=run_lab(CQ,F,n,D=D,label=lam)
    key=(mode,)
    stats['graphs']+=1
    stats['maxn_%d'%max(n)]+=1
    stats['sumn_ge_%d'%(sum(n)//4*4)]+=1
    if st!='LABELPASS':
        stats['LABELFAIL']+=1
        log.write(json.dumps(dict(name=name,F=F,D=D,n=n,lam=lam,st=st,CQ=CQ,adj=[sorted(a) for a in I.adj],C=sorted(I.C)))+'\n'); log.flush()
        return
    st2,_=run_lab(CQ,F,n,D=D)
    if st2!='OPEN':
        stats['CLOSED_REAL_'+st2]+=1
        log.write(json.dumps(dict(name=name,F=F,D=D,n=n,st=st2,CQ=CQ,adj=[sorted(a) for a in I.adj],C=sorted(I.C)))+'\n'); log.flush()
        return
    stats['open_ok']+=1
    # activity: how often does bumping a coordinate close?
    for i in range(4):
        m=list(n); m[i]+=1
        if m[i]<=D-0 and run_lab(CQ,F,m,D=D)[0]!='OPEN': stats['bump_closes']+=1; break
if __name__=='__main__':
    mode=sys.argv[1]; N=int(sys.argv[2]); seed=int(sys.argv[3])
    rng=random.Random(seed); stats=collections.Counter(); log=open(f'gt_fail_{mode}_{seed}.jsonl','w')
    t=time.time()
    for i in range(N):
        trial(rng,mode,stats,log)
        if i%100==99: print(i+1,dict(stats),round(time.time()-t),flush=True)
    print('FINAL',dict(stats))
