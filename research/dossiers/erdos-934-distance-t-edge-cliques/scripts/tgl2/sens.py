import tgl2_budget as B
from mpmath import mpf, floor
for t in [4,5,6,10]:
    base=B.threshold(t)
    B.KOUT_T=mpf(3000); k5=B.threshold(t); B.KOUT_T=mpf(1000)
    B.SHARPEN=False; nos=B.threshold(t); B.SHARPEN=True
    B.K3=mpf('20.02'); k3g=B.threshold(t); B.K3=mpf(44)
    print(f"t={t}: sharpened 10^{float(base):.3f} | DS5 x3 10^{float(k5):.3f} | unsharpened 10^{float(nos):.3f} | K3=20.02 10^{float(k3g):.3f}",flush=True)
