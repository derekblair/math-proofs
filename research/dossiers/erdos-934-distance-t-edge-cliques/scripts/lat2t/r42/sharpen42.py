# Round 42: per-root margin SHARPENING for positive-Mub (stage-2 survivor) profiles, same per-root stage-2 model as
# r38/refine38.py.  If stage2f (beta = 15) kills the profile with lhs replaced by lhs - t, then every root with this profile
# has M(v) = lhs - rhs < t, so Mub = t is valid (t <= M1).  Smallest t on an integer grid by bisection; timeouts count as
# "not killed" (so they can only make Mub larger = weaker, never unsound).
# Output: /var/tmp/e934/r42_mubpos.pkl {P index: Mub}.
import pickle,sys,random,signal,os,math
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22'); sys.path.insert(0,'../r23')
from stage1_beta import run_beta
import g6_stage2f as S2
from multiprocessing import Pool
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
M1=pickle.load(open('/var/tmp/e934/r27_M1.pkl','rb'))
surv1=[i for i in range(len(P)) if M1[i]>=0]; random.Random(2).shuffle(surv1)
K6,N,S=run_beta(4,40,240,15,P); random.Random(2).shuffle(S)
POS={i:j for j,i in enumerate(surv1)}
TL=int(os.environ.get('TL','120'))
def kills(j,s):
    p,x,lhs=S[j]
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(TL)
    try: st,_=S2.stage2f(p,x,lhs+s,3,2,node_cap=3*10**6,beta=15)
    except TimeoutError: st='timeout'
    signal.alarm(0); return st in ('killed','killed-s1')
def job(i):
    j=POS[i]; m1=float(M1[i]); hi=math.ceil(m1)
    assert S[j][0]==P[i], 'stage-1 survivor order mismatch'
    if kills(j,0): return i,('killed-at-0',None)
    lo=0                      # invariant: kills(j,-hi) or hi >= M1 (trivially valid); not kills(j,-lo)
    while hi-lo>1:
        mid=(lo+hi)//2
        if kills(j,-mid): hi=mid
        else: lo=mid
    return i,(min(hi,m1),m1)
if __name__=="__main__":
    todo=[int(a) for a in sys.argv[1].split(',')]
    f='/var/tmp/e934/r42_mubpos.pkl'; D=pickle.load(open(f,'rb')) if os.path.exists(f) else {}
    RETRY=os.environ.get('RETRY')=='1'   # round 42b: retry unsharpened (Mub==M1) profiles with a longer TL; keep the min
    todo=[i for i in todo if i in POS and (i not in D or (RETRY and D[i][0]!='killed-at-0' and D[i][0]>=D[i][1]))]
    with Pool(int(sys.argv[2])) as pool:
        for i,v in pool.imap_unordered(job,todo):
            if i in D and v[0]!='killed-at-0' and D[i][0]!='killed-at-0': v=(min(v[0],D[i][0]),v[1])
            D[i]=v; print(i,'Mub_sharp %s (M1 %s)'%v if v[0]!='killed-at-0' else 'KILLED at s=0 (stage2)',flush=True); pickle.dump(D,open(f,'wb'))
