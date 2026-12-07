# Round 38: true negative margin bounds for stage2-killed profiles. If stage2f (beta = 15) still kills the profile with
# lhs replaced by lhs + s, then that root's summed-inequality contribution is < -s, so Mub = -s is valid.
# Largest s on the grid {0, 5, 10, ...} by bisection. Output: /var/tmp/e934/r38_mub.pkl {P index: Mub}.
import pickle,sys,random,signal,os
from fractions import Fraction as F
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22'); sys.path.insert(0,'../r23')
from stage1_beta import run_beta
import g6_stage2f as S2
from multiprocessing import Pool
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
M1=pickle.load(open('/var/tmp/e934/r27_M1.pkl','rb'))
surv1=[i for i in range(len(P)) if M1[i]>=0]; random.Random(2).shuffle(surv1)
K6,N,S=run_beta(4,40,240,15,P); random.Random(2).shuffle(S)
POS={i:j for j,i in enumerate(surv1)}
TL=int(os.environ.get('TL','60'))
def kills(j,s):
    p,x,lhs=S[j]
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(TL)
    try: st,_=S2.stage2f(p,x,lhs+s,3,2,node_cap=3*10**6,beta=15)
    except TimeoutError: st='timeout'
    signal.alarm(0); return st in ('killed','killed-s1')
def job(i):
    j=POS[i]
    if not kills(j,0): return i,None
    lo,hi=0,5
    while hi<=640 and kills(j,hi): lo,hi=hi,hi*2
    while hi-lo>5:
        mid=(lo+hi)//2
        if kills(j,mid): lo=mid
        else: hi=mid
    return i,-lo
if __name__=="__main__":
    todo=[int(a) for a in sys.argv[1].split(',')]
    f='/var/tmp/e934/r38_mub.pkl'; D=pickle.load(open(f,'rb')) if os.path.exists(f) else {}
    todo=[i for i in todo if i not in D and i in POS]
    with Pool(int(sys.argv[2])) as pool:
        for i,v in pool.imap_unordered(job,todo):
            D[i]=v; print(i,v,flush=True); pickle.dump(D,open(f,'wb'))
