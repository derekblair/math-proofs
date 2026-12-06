from v_t3sqf_budget import *
import v_sqf_budget as B
from mpmath import mpf
for th in ['0.2','0.22','0.25','0.26']:
    row=[f"th={th}"]
    for K3 in ['44','20.01','60.03','132']:
        l=thresh(th,K3=mpf(K3)); row.append(f"K{K3}:10^{float(l):.3f}")
    l=thresh(th,MINE=True); row.append(f"MINE:10^{float(l):.3f}")
    l=thresh(th,K3=mpf(132),K5=mpf(3000)); row.append(f"K132+K5x3:10^{float(l):.3f}")
    print(' | '.join(row), flush=True)
for e in ['1e-10','2e-10','3e-10','5e-10','1e-9']:
    for th in ['0.2','0.25']:
        row=[f"eps={e} th={th}"]
        for nm,kw in [('K44',{}),('K20.01',{'K3':mpf('20.01')}),('K60.03',{'K3':mpf('60.03')}),('K132',{'K3':mpf(132)}),('K132+K5x3',{'K3':mpf(132),'K5':mpf(3000)}),('K44,6rho',{'RHOE':6}),('MINE',{'MINE':True})]:
            b=run(mpf(e),th,**kw); row.append(f"{nm}:{float(b[0]):.4f}" if b else f"{nm}:FAIL")
        print(' | '.join(row), flush=True)
