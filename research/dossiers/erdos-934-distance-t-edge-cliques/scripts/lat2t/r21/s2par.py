# Parallel driver for g6_stage2 on the k = 4 Stage-1 survivors (my own Stage 1, alpha2 = 40, alpha3 = 240, no beta).
import pickle,sys,signal
from multiprocessing import Pool
from fractions import Fraction as F
from g6_stage1 import sqlo, Neps
from g6_stage2 import stage2
S=pickle.load(open('/var/tmp/e934/r21_s1surv4.pkl','rb'))
def job(i):
    p,x,mg=S[i]
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(int(sys.argv[2]) if len(sys.argv)>2 else 120)
    try:
        lo=sqlo(x['LB0'])-x['Ebad']-Neps(p,2); lhs=mg+(lo*lo if lo>0 else 0)
        st,m2=stage2(p,x,lhs,3,2)
    except TimeoutError: st,m2='timeout',None
    signal.alarm(0)
    return i,st,m2
if __name__=="__main__":
    from collections import Counter
    c=Counter(); out=[]
    with Pool(int(sys.argv[1])) as pool:
        for n,(i,st,m2) in enumerate(pool.imap_unordered(job,range(len(S)),chunksize=4)):
            c[st]+=1; out.append((i,st,m2))
            if n%100==0: print(n,dict(c),flush=True)
    print("FINAL",dict(c),flush=True)
    pickle.dump(out,open('/var/tmp/e934/r21_s2par.pkl','wb'))
