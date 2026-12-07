import pickle,sys
sys.path.insert(0,'../r21')
from fractions import Fraction as F
from g6_stage1 import sqlo, sqhi, Neps, Xov
from g6_stage2c import stage2c, setup
S=pickle.load(open('/var/tmp/e934/r21_s1surv4.pkl','rb'))
for p,x,mg in S[:12]:
    lo=sqlo(x['LB0'])-x['Ebad']-Neps(p,2); lhs=mg+(lo*lo if lo>0 else 0)
    s=setup(p,3); th=sqlo(x['LB0'])-s['resid']-s['other']-Neps(p,2)-sqhi(lhs)
    st,info=stage2c(p,x,lhs,3,2)
    print(st,(p['cp2'],p['e']),'Xov',Xov(p),'n2',len(s['v2w']),'n4',s['n4'],'Dtot',s['Dtot'],'theta^2 %.0f'%float(th*th),'U %.0f LB0 %.0f lhs %.0f'%(float(x['U']),float(x['LB0']),float(lhs)),'resid+oth %.1f Ne %.1f'%(float(s['resid']+s['other']),float(Neps(p,2))),info if st=='surv' else '')
