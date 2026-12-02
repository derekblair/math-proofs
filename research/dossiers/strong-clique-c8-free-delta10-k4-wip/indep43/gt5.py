import random,json,sys,time,collections
from sampler_g import sample
from runq import run_g
from gt import sparseQ
rows=[json.loads(l) for l in open('../search/cells_w5.jsonl')]
Qs={r['Q']:r['CQ'] for r in rows}
F5=[[(0,1),(0,2),(1,2)],[(1,3),(2,3),(3,4)],[(0,1),(2,3)],[(0,1),(0,2),(0,3),(0,4)],[(1,2),(2,3),(3,4),(1,4)],[(3,4)],[(0,1),(1,2),(2,3),(3,4),(0,4)]]
def trial(rng,stats,log,mode):
    F=rng.choice(F5)
    if mode=='w5': name=rng.choice(list(Qs)); CQ=Qs[name]; D=10
    else: name=rng.choice(list(sparseQ)); CQ=sparseQ[name]; D=rng.choice([6,7,8,10])
    nq=max(max(e) for e in CQ)+1; nw=rng.randint(4,12)
    I=sample(F,CQ,nq,nw,D,rng,steps=rng.choice([200,500]),nu=5)
    if I is None: stats['gen_fail']+=1; return
    chk=I.real_check()
    if chk!='ok': stats['BADGEN_'+chk]+=1; return
    n=I.nvec(); lam=I.lam(); stats['graphs']+=1
    st,out=run_g(CQ,F,n,D,5,label=lam)
    if st!='LABELPASS':
        stats['LABELFAIL']+=1
        log.write(json.dumps(dict(name=name,F=F,D=D,n=n,lam=lam,st=st,CQ=CQ,adj=[sorted(a) for a in I.adj],C=sorted(I.C)))+'\n'); log.flush(); return
    st2,_=run_g(CQ,F,n,D,5)
    if st2!='OPEN':
        stats['CLOSED_REAL_'+st2]+=1
        log.write(json.dumps(dict(name=name,F=F,D=D,n=n,st=st2,CQ=CQ,adj=[sorted(a) for a in I.adj],C=sorted(I.C)))+'\n'); log.flush(); return
    stats['open_ok']+=1
    for i in range(5):
        m=list(n); m[i]+=1
        if run_g(CQ,F,m,D,5)[0]!='OPEN': stats['bump_closes']+=1; break
if __name__=='__main__':
    mode=sys.argv[1]; N=int(sys.argv[2]); seed=int(sys.argv[3])
    rng=random.Random(seed); stats=collections.Counter(); log=open(f'gt5_fail_{mode}_{seed}.jsonl','w'); t=time.time()
    for i in range(N):
        trial(rng,stats,log,mode)
        if i%100==99: print(i+1,dict(stats),round(time.time()-t),flush=True)
    print('FINAL',dict(stats))
