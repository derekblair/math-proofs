import pickle
from fractions import Fraction as F
v={}
src=open('verify_r10.py').read().split("if __name__")[0]; exec(compile(src,'v','exec'),v)
P=v['enumerate_profiles'](4); ev=[v['eval_profile'](p,3,2) for p in P]
K6,_,_=v['compute_K6'](4,P,ev); N4=v['compute_Nge4_c6'](P)
out=[]
for p,e in zip(P,ev):
    lo=v['sqrt_lo'](e['LB0'])-e['Ebad_hi']-e['Ne']; rhs=lo*lo if lo>0 else F(0)
    credit=40*p['Xov']+(240-80)*v['min_X3'](p); supply=160*p['cp2']+720*p['cp3']+F(N4,6)*45*e['c6']
    lhs=e['U']+4*K6*e['c6']+supply-credit
    if lhs-rhs>=0:
        st,mg=v['stage2_test'](p,e,3,2,lhs,45)
        if st=='surv': out.append((p,{k:e[k] for k in ('T_max','N_good')}))
print(len(out)); pickle.dump(out,open('surv4.pkl','wb'))
