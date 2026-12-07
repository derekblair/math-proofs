import sys; sys.argv=['x']
import importlib.util
spec=importlib.util.spec_from_file_location('v','verify_r10.py'); v=importlib.util.module_from_spec(spec)
src=open('verify_r10.py').read().split("if __name__")[0]; exec(compile(src,'v','exec'),v.__dict__)
from fractions import Fraction as F
P=v.enumerate_profiles(3); ev=[v.eval_profile(p,2,2) for p in P]
K6,_,_=v.compute_K6(3,P,ev); N4=v.compute_Nge4_c6(P)
rows=[]
for p,e in zip(P,ev):
    lo=v.sqrt_lo(e['LB0'])-e['Ebad_hi']-e['Ne']; rhs=lo*lo if lo>0 else F(0)
    credit=20*p['Xov']+0*v.min_X3(p); supply=80*p['cp2']+120*p['cp3']
    lhs=e['U']+4*K6*e['c6']+supply-credit; rows.append((float(lhs-rhs),p,e,float(lhs),float(rhs),credit,supply))
rows.sort(key=lambda r:-r[0])
for r in rows[:12]:
    p,e=r[1],r[2]; print(round(r[0],2),(p['cp2'],p['cp3'],p['e'],p['lam2']),'Xov',p['Xov'],'n111,222,333',p['n111'],p['n222'],p['n333'],p['nonfree'],'U',float(e['U']),'LB0',float(e['LB0']),'Eb',float(e['Ebad_hi']),'Ne',float(e['Ne']),'cred',r[5],'sup',r[6])
