import sys; sys.path.insert(0,'/var/tmp/ver934-9')
from mpmath import mpf
import v_lat_budget as M
mode=sys.argv[1]
R=dict(K3=mpf(132),K5=mpf(3000),strict=True)
if mode=='quotes':
    Q={3:8,4:9,5:9,6:9,8:10,10:11,12:11,16:12,20:14,30:17,50:23,100:38,150:53,200:68}
    for t,k in Q.items():
        for nm,kw in [('robust',R),('base',dict(strict=False)),('strict44',dict(strict=True))]:
            e=mpf(10)**(-k); r=M.opt(t,e,**kw)
            if r is None: print(f"t={t} 1e-{k} {nm}: NO FEASIBLE",flush=True); continue
            v,s=M.cert(t,e,r[1],**kw); print(f"t={t} 1e-{k} {nm}: total={float(v):.4e} norm={float(v*2**t):.4f} side={s} P={[float(x) for x in r[1]]}",flush=True)
elif mode=='eps0':
    for t in [int(x) for x in sys.argv[2:]]:
        a=M.eps0(t,**R); b=M.eps0(t,strict=False)
        print(f"t={t} eps0 robust=10^{float(a):.3f} baseline(K3=44,min caps)=10^{float(b):.3f}",flush=True)
elif mode=='uni':
    A,B,t0,t1=float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]); worst=None
    for t in range(t0,t1+1):
        e=mpf(10)**(-(mpf(A)*t+mpf(B))); r=M.opt(t,e,**R)
        if r is None: print(f"t={t} FAIL none",flush=True); continue
        v,s=M.cert(t,e,r[1],**R); nv=float(v*2**t)
        print(f"t={t} norm={nv:.4f} side={s} {'OK' if (s and v<0) else 'FAIL'}",flush=True)
        if worst is None or nv>worst[0]: worst=(nv,t)
    print("WORST",worst,flush=True)
