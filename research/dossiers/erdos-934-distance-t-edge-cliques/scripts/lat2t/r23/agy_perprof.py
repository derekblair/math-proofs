# Runs neon28's corrected verifier (r22/verify_r10_beta2.py) at beta=15 and records the per-profile Stage-2 verdict,
# keyed the same way as r21/cmp_agy.akey, so it can be compared with my Stage 2.
import pickle,sys
v={}; src=open('../r22/verify_r10_beta2.py').read().split("if __name__")[0]; exec(compile(src,'v','exec'),v)
def akey(p):
    nf=tuple(sorted(((t[0],t[1],t[2],t[3]),c) for t,c in p['nonfree']))
    return (p['cp2'],p['cp3'],p['e'],p['lam2'],p['n111'],p['n222'],p['n333'],nf,tuple(p['edges']))
F=v['F']; kp=4; a2,a3,beta=40,240,15; fmax,Cmax=3,2
P=v['enumerate_profiles'](kp); ev=[v['eval_profile'](p,fmax,Cmax) for p in P]
K6,_,_=v['compute_K6'](kp,P,ev); N=v['compute_Nge4_c6'](P); out={}
for p,e in zip(P,ev):
    lo=v['sqrt_lo'](e['LB0'])-e['Ebad_hi']-e['Ne']; rhs=lo*lo if lo>0 else F(0)
    lhs=e['U']+4*K6*e['c6']+4*a2*p['cp2']+3*a3*p['cp3']+F(2*N,6)*beta*e['c6']-a2*p['Xov']-(a3-2*a2)*v['min_X3'](p)
    if lhs-rhs<0: continue
    st,mg=v['stage2_test'](p,e,fmax,Cmax,lhs,beta,exact_slack_limit=3); out[akey(p)]=(st,mg)
from collections import Counter
print(len(out),Counter(s for s,m in out.values())); pickle.dump(out,open('/var/tmp/e934/r23_agy15.pkl','wb'))
