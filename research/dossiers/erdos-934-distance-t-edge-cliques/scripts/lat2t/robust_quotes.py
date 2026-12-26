# per-t robust quote: smallest k >= baseline such that 1e-k certifies under K3=132, DS(5)x3, strict caps
import sys; sys.path.insert(0,'/workspace/hp_934_pr/research/dossiers/erdos-934-distance-t-edge-cliques/scripts/lat2t')
import lat2t_budget as L
from mpmath import mpf
L.K3 = mpf(132); L.KOUT = 3*mpf(1000)
base = {3:8,4:8,5:8,6:9,8:9,10:10,12:11,16:12,20:13,30:16,50:22,100:37,150:52,200:67}
for t,k in base.items():
    while True:
        r = L.best(t, mpf(10)**(-k), True)
        if r is not None:
            tot, ok = L.certify(t, mpf(10)**(-k), r[1], True)
            if tot < 0 and ok: break
        k += 1
    print(f"t={t} baseline 1e-{base[t]} robust 1e-{k} total={float(tot):.4e} norm={float(tot*2**t):.4f} side={ok} (K3=132, DS5x3, strict)", flush=True)
