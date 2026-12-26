# For profiles neon28 calls 'infeas' but my stage2d keeps, test my witness against neon28's own feasibility checks.
import pickle,sys,signal
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
from stage1_beta import run_beta
import g6_stage2d as G
from g6_enum import key
v={}; src=open('../r22/verify_r10_beta2.py').read().split("if __name__")[0]; exec(compile(src,'v','exec'),v)
AG=pickle.load(open('/var/tmp/e934/r23_agy15.pkl','rb'))
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); K6,N,S=run_beta(4,40,240,15,P)
PA={}
for p in v['enumerate_profiles'](4):
    nf=tuple(sorted(((t[0],t[1],t[2],t[3]),c) for t,c in p['nonfree']))
    PA[(p['cp2'],p['cp3'],p['e'],p['lam2'],p['n111'],p['n222'],p['n333'],nf,tuple(p['edges']))]=p
done=0
for p,x,lhs in S:
    ag=AG.get(key(p))
    if ag is None or ag[0]!='infeas': continue
    def h(*a): raise TimeoutError
    signal.signal(signal.SIGALRM,h); signal.alarm(20)
    try: st,_=G.stage2d(p,x,lhs,3,2,beta=15)
    except TimeoutError: st='timeout'
    signal.alarm(0)
    if st!='surv' or not G.LAST: continue
    B,A,a,L,bs=G.LAST; z=[B[i]-A[i] for i in range(6)]
    print("profile",key(p)[:7],"types",p['types'],"E",p['E'])
    print("  my witness a",a,"b",bs,"L",L,"z",z)
    done+=1
    if done>=4: break
