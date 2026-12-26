import sys; sys.path.insert(0,'/var/tmp/ver934-6')
from v_tgl2_budget import *
f=lambda x: mp.nstr(x,5)
T,s=total(4,mpf('1e-250'),mpf('1e-80')); print("formal t=4",f(T),"expect",f(mpf(-54)/256),flush=True)
T,s=total(5,mpf('1e-250'),mpf('1e-80')); print("formal t=5",f(T),"expect",f(-54*mpf(4)**-5+432*4*mpf(4)**-10),flush=True)
Q={4:-12,5:-14,6:-15,7:-16,8:-17,9:-19,10:-20,11:-21,12:-22,16:-27,20:-32,30:-44,50:-68,100:-129}
for t in [int(x) for x in sys.argv[1:]] or Q:
    e=mpf(10)**Q[t]; th=thresh(t); n=mpf(4)**t/54
    row=[f"t={t} eps0=10^{float(th):.3f} quote 1e{Q[t]}"]
    for lab,kw in (("K44",{}),("K132",dict(K3=mpf(132))),("K20.02",dict(K3=mpf('20.02'))),("K60.06",dict(K3=mpf('60.06'))),("K5x3",dict(K5=mpf(3000))),("unsharp",dict(sharp=False))):
        b=best(t,e,**kw); row.append(f"{lab}:{f(b[0]) if b else 'INFEAS'}(n{f(b[0]*n) if b else ''})")
    if t in (4,5,6,10): row.append(f"breakK3={f(breakK3(t,e))}")
    print(" | ".join(row),flush=True)
