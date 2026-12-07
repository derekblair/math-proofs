import pickle,sys,time,itertools,numpy as np
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r27')
import gen27, bb28
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
sel=[p for p in P if p['cp2']==1 and p['e']==0 and p['n222']==1 and p['types']==(((3,3,4,1),4),((4,4,4,0),4)) and p['n333']==238]
sel=[q for q in sel if q['E'].get((3,4))==4 and q['E'].get((3,3))==361]; p=sel[0]; print(len(sel),p['E'])
perms=list(itertools.permutations(range(6))); seen=set()
for anc in itertools.product(gen27.Q,repeat=p['cp2']):
    cf=min(tuple(sorted(tuple(sorted((pm[x],pm[y]))) for x,y in anc)) for pm in perms)
    if cf in seen: continue
    seen.add(cf)
    var,A,lo,hi,ub=gen27.build(p,None,cf)
    lo=np.array(lo,dtype=float); hi=np.array(hi,dtype=float); ub=np.array(ub,dtype=float); ub[~np.isfinite(ub)]=2000.0   # implied: every variable is <= one of its equality-row totals (< 2000)
    t=time.time(); r=bb28.bb(A,lo,hi,np.zeros(len(var)),ub,np.ones(len(var)),maxnodes=int(sys.argv[1]),prio=[{'z':0,'n':1,'l':2,'e':3}[k[0]] for k in sorted(var,key=var.get)])
    print("anchor",cf,"vars",len(var),"rows",len(lo),r,"%.0fs"%(time.time()-t),flush=True)
