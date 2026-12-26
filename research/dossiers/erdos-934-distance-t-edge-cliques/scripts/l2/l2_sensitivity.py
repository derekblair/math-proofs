# Sensitivity of the L2 budget (CANDIDATE), eta1=1/20, theta=1/5.
import l2_budget as L
from mpmath import mpf
print('baseline eps0 = 10^%.3f'%float(L.threshold(eta1=mpf('0.05'))))
L.K_C0=mpf(132); print('DS-3 constant 132 (x3): eps0 = 10^%.3f'%float(L.threshold(eta1=mpf('0.05'))))
L.K_C0=mpf(44); L.K_OUT=mpf(6000); print('DS-5 constant 6000 (x3): eps0 = 10^%.3f'%float(L.threshold(eta1=mpf('0.05'))))
L.K_OUT=mpf(2000)
for th in ('0.1','0.25'): print('theta',th,': eps0 = 10^%.3f'%float(L.threshold(eta1=mpf('0.05'),theta=mpf(th))))
# robust value under DS-3 x3 (bound sign at 10^-11 and 10^-11.1)
L.K_C0=mpf(132)
for e in ('-11','-11.1'): print('DS-3 132 at eps=10^%s: best bound = %.6f'%(e,float(L.best(mpf(10)**mpf(e),eta1=mpf('0.05'))[0])))
L.K_C0=mpf(44)
