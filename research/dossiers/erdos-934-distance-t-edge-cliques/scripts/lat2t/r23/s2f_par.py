# Rerun stage2f (joint-budget tau) on the stage2e survivors and timeouts at beta=15.
# Arguments: workers, cap_seconds, node_cap.
import pickle,sys,signal,random
from multiprocessing import Pool
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
from stage1_beta import run_beta
from g6_stage2f import stage2f
BETA=15; CAP=int(sys.argv[2]); NC=int(sys.argv[3])
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
K6,N,S=run_beta(4,40,240,BETA,P); random.Random(2).shuffle(S)
_,prev=pickle.load(open('/var/tmp/e934/r23_s2e15.pkl','rb'))
IDX=sorted(i for i,st in prev if st in ('surv','timeout')); PREV=dict(prev)
def job(i):
    p,x,lhs=S[i]
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(CAP)
    try: st,info=stage2f(p,x,lhs,3,2,node_cap=NC,beta=BETA)
    except TimeoutError: st='timeout'
    signal.alarm(0); return i,st
if __name__=="__main__":
    from collections import Counter
    print("rerun",len(IDX),Counter(PREV[i] for i in IDX),flush=True)
    c=Counter(); out=[]
    with Pool(int(sys.argv[1])) as pool:
        for n,(i,st) in enumerate(pool.imap_unordered(job,IDX,chunksize=1)):
            c[(PREV[i],st)]+=1; out.append((i,st))
            if n%25==0: print(n,dict(c),flush=True)
    print("FINAL",dict(c),flush=True); pickle.dump(out,open('/var/tmp/e934/r24_s2f15.pkl','wb'))
