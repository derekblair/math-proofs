import sys
from mpmath import mpf
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import l2_rho7 as L, tgl2_rho7 as G
b=L.best(mpf(10)**-11); print("L2 t=3 at 1e-11 with 7rho:", float(b[0]) if b else None, "thresh", float(L.thresh()), flush=True)
b=L.best(mpf(10)**-11, K3=mpf(132)); print("L2 t=3 at 1e-11 with 7rho, K3=132:", float(b[0]) if b else None, flush=True)
for t,c in [(4,-12),(5,-14),(6,-15),(10,-20),(20,-32),(100,-129)]:
    b=G.best(t,mpf(10)**c); b2=G.best(t,mpf(10)**c,K3=mpf(132))
    print(f"TGEN_L2 t={t} 1e{c} 7rho: norm {float(b[0]*4**t/54):.4f}  K132: {float(b2[0]*4**t/54):.4f}", flush=True)
