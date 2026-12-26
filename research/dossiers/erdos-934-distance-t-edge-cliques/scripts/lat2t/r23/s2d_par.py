import pickle,sys,signal,random
from multiprocessing import Pool
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
from stage1_beta import run_beta
from g6_stage2d import stage2d
BETA=int(sys.argv[3]); CAP=int(sys.argv[2])
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
K6,N,S=run_beta(4,40,240,BETA,P); random.Random(2).shuffle(S)
def job(i):
    p,x,lhs=S[i]
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(CAP)
    try: st,info=stage2d(p,x,lhs,3,2,beta=BETA)
    except TimeoutError: st='timeout'
    signal.alarm(0); return i,st
if __name__=="__main__":
    from collections import Counter
    print("beta",BETA,"K6",K6,"N>=4",N,"stage1 survivors",len(S),flush=True)
    c=Counter(); out=[]
    M=int(sys.argv[4]) if len(sys.argv)>4 else len(S)
    with Pool(int(sys.argv[1])) as pool:
        for n,(i,st) in enumerate(pool.imap_unordered(job,range(M),chunksize=2)):
            c[st]+=1; out.append((i,st))
            if n%100==0: print(n,dict(c),flush=True)
    print("FINAL",dict(c),flush=True); pickle.dump((BETA,out),open(f'/var/tmp/e934/r23_s2d{BETA}.pkl','wb'))
