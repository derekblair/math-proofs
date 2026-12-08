# Round 52 step 3 (scoping): cost probe for stage2f/2e leaf certificates. For sampled certificate kills, rerun the kill at the
# recorded s and report search-tree size (nodes) and time; a certificate = this tree's prune/leaf records, so cost ~ nodes.
import sys,os,json,gzip,time,random,pickle
os.environ['NEPS']='old'
import neg49
sys.path.insert(0,'../r23')
import g6_stage2e as S2E, g6_stage2f as S2F
from multiprocessing import Pool
def run(a):
    i,s,kind=a; j=neg49.POS[id(neg49.P[i])]; p,x,lhs=neg49.S[j]; t=time.time()
    f=S2E.stage2e if kind=='s2e' else S2F.stage2f
    st,info=f(p,x,lhs+s,3,2,node_cap=3*10**6,beta=15)
    return i,s,kind,st,info if isinstance(info,int) else None,round(time.time()-t,1)
if __name__=="__main__":
    X=json.load(gzip.open(sys.argv[1],'rt')); npi=X['meta']['n_pi']
    live=[c for c in X['cols'][:npi] if c[1] is None and c[4]]
    mn=sorted({(c[6],-int(c[2])) for c in live if c[3]=='MUBNEG'}); k0=sorted({c[6] for c in live if c[3]=='KILL0'})
    R=random.Random(52); jobs=[(i,s,'s2f') for i,s in R.sample(mn,10)]+[(i,0,'s2e') for i in R.sample(k0,3)]+[(90036,-31,'s2f')]
    out=[]
    with Pool(int(os.environ.get('NP','4'))) as pool:
        for r in pool.imap_unordered(run,jobs): print(r,flush=True); out.append(r)
    json.dump(dict(sample=out,n_mubneg_profiles=len(mn),n_kill0_profiles=len(k0)),open('/var/tmp/e934/r52_leafcost.json','w'))
