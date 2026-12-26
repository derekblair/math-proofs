# Round 49: negative margin bounds for margin-0 LP partners (same logic as r38/refine38.py), with the stage-2 theta using
# the reviewed / proposed projected N_eps (Lemmas 47.1, 47.2, 48.1 via r48/hmub48.Neps48; h = -1 for cp2 != 2).
# If stage2f (beta = 15) kills the profile with lhs replaced by lhs + s, every root with this profile has margin < -s,
# so Mub = -s is valid.  Largest s on an integer grid by bisection; a timeout counts as "not killed" (only weaker).
# NEPS=old uses the original R10 N_eps (to separate what 48.1 contributes).
import pickle,sys,signal,os,math
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22'); sys.path.insert(0,'../r23'); sys.path.insert(0,'../r48'); sys.path.insert(0,'../r47')
from fractions import Fraction as F
from stage1_beta import run_beta
import g6_stage2f as S2, g6_stage1 as S1
from hmub48 import Neps48
from multiprocessing import Pool
if os.environ.get('NEPS','new')=='new':
    S2.Neps=lambda p,Cmax: Neps48(p,Cmax,-1 if p['cp2']!=2 else int(os.environ.get('H','2')))
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
K6,N,S=run_beta(4,40,240,15,P); POS={}
for j,s in enumerate(S): POS[id(s[0])]=j
TL=int(os.environ.get('TL','300')); HI=int(os.environ.get('HI','600')); STEP=int(os.environ.get('STEP','1'))
def kills(j,s):
    p,x,lhs=S[j]
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(TL)
    try: st,_=S2.stage2f(p,x,lhs+s,3,2,node_cap=3*10**6,beta=15)
    except TimeoutError: st='timeout'
    signal.alarm(0); return st in ('killed','killed-s1')
def job(i):
    if id(P[i]) not in POS: return i,('stage1-killed',None)
    j=POS[id(P[i])]
    if not kills(j,0): return i,('surv-at-0',None)
    lo,hi=0,HI//STEP          # grid s = STEP*k
    if kills(j,hi*STEP): return i,(-hi*STEP,'cap')
    while hi-lo>1:
        mid=(lo+hi)//2
        if kills(j,mid*STEP): lo=mid
        else: hi=mid
    return i,(-lo*STEP,None)
if __name__=="__main__":
    todo=[int(a) for a in sys.argv[1].split(',')]; f=os.environ.get('OUT','/var/tmp/e934/r49_neg.pkl')
    from fp49 import fingerprint
    FP,FD=fingerprint(os.environ.get('NEPS','new'))
    D=pickle.load(open(f,'rb')) if os.path.exists(f) else {'__fp__':FP,'__fpdata__':FD}
    if D.get('__fp__')!=FP:   # round 51: refuse to merge into an output made with different inputs/settings (board _103)
        sys.exit('REFUSED: %s has fingerprint %s, current %s'%(f,D.get('__fp__'),FP))
    with Pool(min(len(todo),int(os.environ.get('NP','6')))) as pool:
        for i,v in pool.imap_unordered(job,todo):
            D[i]=v; print(i,v,flush=True); pickle.dump(D,open(f,'wb'))
