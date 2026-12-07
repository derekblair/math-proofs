import pickle,sys,signal
sys.path.insert(0,'../r21')
from multiprocessing import Pool
from g6_enum import key
import gen_exact as G
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); keep=pickle.load(open('/var/tmp/e934/r24_s2e_alive_keys.pkl','rb'))
L=[p for p in P if key(p) in keep]
CORE=[k for k in keep]  # all
def job(i):
    p=L[i]
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(int(sys.argv[2]))
    try: st,a,n=G.test(p,lp=(sys.argv[3]=='lp'))
    except TimeoutError: st,a,n='timeout',None,0
    signal.alarm(0); return i,st,n
if __name__=="__main__":
    from collections import Counter
    c=Counter(); out=[]
    order=sorted(range(len(L)),key=lambda i:(L[i]['cp2']+L[i]['cp3']+L[i]['e'],len(L[i]['types'])))
    with Pool(int(sys.argv[1])) as pool:
        for n,(i,st,m) in enumerate(pool.imap_unordered(job,order)):
            c[st]+=1; out.append((key(L[i]),st))
            if n%10==0: print(n,dict(c),flush=True)
    print("FINAL",dict(c),flush=True); pickle.dump(out,open('/var/tmp/e934/r26_gen.pkl','wb'))
