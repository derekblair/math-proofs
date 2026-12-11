import pickle,sys,signal
from multiprocessing import Pool
sys.path.insert(0,'../r21')
from g6_stage1 import sqlo, Neps
from g6_stage2c import stage2c
S=pickle.load(open('/var/tmp/e934/r21_s1surv4.pkl','rb'))
CAP=int(sys.argv[2])
def job(i):
    p,x,mg=S[i]
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(CAP)
    try:
        lo=sqlo(x['LB0'])-x['Ebad']-Neps(p,2); lhs=mg+(lo*lo if lo>0 else 0)
        st,info=stage2c(p,x,lhs,3,2)
    except TimeoutError: st,info='timeout',None
    signal.alarm(0); return i,st
if __name__=="__main__":
    from collections import Counter
    c=Counter(); out=[]
    N=int(sys.argv[3]) if len(sys.argv)>3 else len(S)
    with Pool(int(sys.argv[1])) as pool:
        for n,(i,st) in enumerate(pool.imap_unordered(job,range(N),chunksize=2)):
            c[st]+=1; out.append((i,st))
            if n%50==0: print(n,dict(c),flush=True)
    print("FINAL",dict(c),flush=True); pickle.dump(out,open('/var/tmp/e934/r22_s2c.pkl','wb'))
