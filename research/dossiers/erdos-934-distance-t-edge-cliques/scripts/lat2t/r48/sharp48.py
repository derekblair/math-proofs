# Round 48: longer stage2f sharpening for 71638 (same model as r42/sharpen42.py, larger TL / node cap).
# kills(t): stage2f(beta=15) kills the profile with lhs replaced by lhs - t  =>  Mub <= t is valid.
import sys,os,pickle,signal,random,time
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22'); sys.path.insert(0,'../r23')
from stage1_beta import run_beta
import g6_stage2f as S2
from multiprocessing import Pool
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
K6,N,S=run_beta(4,40,240,15,P)
BYP={id(s[0]):j for j,s in enumerate(S)}
TL=int(os.environ.get('TL','1500')); CAP=int(os.environ.get('CAP','30000000'))
def job(a):
    i,t=a; j=[k for k,s in enumerate(S) if s[0] is P[i]][0]; p,x,lhs=S[j]
    def h(*_): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(TL); t0=time.time()
    try: st,info=S2.stage2f(p,x,lhs-t,3,2,node_cap=CAP,beta=15)
    except TimeoutError: st,info='timeout',None
    signal.alarm(0); return i,t,st,round(time.time()-t0),float(lhs)
if __name__=="__main__":
    i=int(sys.argv[1]); ts=[int(a) for a in sys.argv[2].split(',')]
    with Pool(len(ts)) as pool:
        for r in pool.imap_unordered(job,[(i,t) for t in ts]): print(*r,flush=True)
