# Round 28 copy of zrun.py processing profiles in reverse order (second worker pool, output r27_zrunB.pkl).
# Round 27: gen27.test_z (IP mode, cp2 anchors, V2 placement as variables) on every duality-alive stage2e survivor or
# timeout (the residual 508). Output: /var/tmp/e934/r27_zrunB.pkl = list of (key, status).
import pickle,sys,signal
sys.path.insert(0,'../r21')
from multiprocessing import Pool
from g6_enum import key
import gen27
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); keep=pickle.load(open('/var/tmp/e934/r24_s2e_alive_keys.pkl','rb'))
L=[p for p in P if key(p) in keep]
TL=int(sys.argv[2])
def job(i):
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(TL+30)
    try: st,c,n=gen27.test_z(L[i],lp=False,tl=TL)
    except TimeoutError: st='timeout'
    signal.alarm(0); return i,st
if __name__=="__main__":
    from collections import Counter
    c=Counter(); out=[]
    with Pool(int(sys.argv[1])) as pool:
        for n,(i,st) in enumerate(pool.imap_unordered(job,range(len(L)-1,-1,-1))):
            c[st]+=1; out.append((key(L[i]),st))
            if st!='killed': p=L[i]; print("  ",st,(p['cp2'],p['cp3'],p['e'],p['lam2']),p['n111'],p['n222'],p['types'],flush=True)
            if n%20==0: print(n,dict(c),flush=True); pickle.dump(out,open('/var/tmp/e934/r27_zrunB.pkl','wb'))
    print("FINAL",len(L),dict(c),flush=True); pickle.dump(out,open('/var/tmp/e934/r27_zrunB.pkl','wb'))
