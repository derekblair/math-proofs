import sys
from fractions import Fraction as F
v={}
src=open('verify_r10.py').read().split("if __name__")[0]; exec(compile(src,'v','exec'),v)
P=v['enumerate_profiles'](3); ev=[v['eval_profile'](p,2,2) for p in P]
K6,_,_=v['compute_K6'](3,P,ev)
for p,e in zip(P,ev):
    lo=v['sqrt_lo'](e['LB0'])-e['Ebad_hi']-e['Ne']; rhs=lo*lo if lo>0 else F(0)
    lhs=e['U']+4*K6*e['c6']+80*p['cp2']+120*p['cp3']-20*p['Xov']
    if lhs-rhs>=0:
        print({k:p[k] for k in ('cp2','cp3','e','Xov','n111','n222','n333')},p['nonfree'],'edges',p['edges'],'mg',float(lhs-rhs),'stage2',v['stage2_test'](p,e,2,2,lhs,0))
